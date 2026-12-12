module
public import Rivet.Interpreter.Syntax

@[expose] public section
namespace Rivet

abbrev Code := BitVec 64 → Option (Fin 256)

def Code.ofBytes (base : BitVec 64) (bytes : List (Fin 256)) : Code := fun address =>
  if base.toNat ≤ address.toNat then bytes[address.toNat - base.toNat]? else none

structure DecodePrefixes where
  word : Bool := false
  rep : Bool := false
  repne : Bool := false
  segment : Bool := false
  fs : Bool := false
  addr32 : Bool := false
  lock : Bool := false
  rex : Nat := 0

mutual
  inductive DecodeState where
    | opcode (p : DecodePrefixes)
    | byte (next : Fin 256 → DecodeReply)
  inductive DecodeReply where
    | more (front : DecodeState)
    | done (finish : BitVec 64 → Op)
    | reject
end

namespace Decode
abbrev Reply := DecodeReply
abbrev Rip := BitVec 64

def byte (next : Nat → Reply) : Reply :=
  .more (.byte fun b => next b.val)

def littleEndian (count : Nat) (next : Nat → Reply) : Reply :=
  let rec read : Nat → Nat → Nat → Reply
    | 0, _, value => next value
    | n+1, shift, value => byte fun b => read n (shift + 8) (value + (b <<< shift))
  read count 0 0

def signed (size value : Nat) : Int := (BitVec.ofNat (8 * size) value).toInt

def imm (size : Nat) (extend : Bool) (next : Int → Reply) : Reply :=
  littleEndian size fun n => next (if extend then signed size n else Int.ofNat n)

def operandWidth (p : DecodePrefixes) : Width :=
  if p.rex.testBit 3 then .qword else if p.word then .word else .dword

def gpr : Nat → Reg
  | 0 => .rax | 1 => .rcx | 2 => .rdx | 3 => .rbx
  | 4 => .rsp | 5 => .rbp | 6 => .rsi | 7 => .rdi
  | 8 => .r8 | 9 => .r9 | 10 => .r10 | 11 => .r11
  | 12 => .r12 | 13 => .r13 | 14 => .r14 | _ => .r15

def gpr32 : Nat → Reg32
  | 0 => .eax | 1 => .ecx | 2 => .edx | 3 => .ebx
  | 4 => .esp | 5 => .ebp | 6 => .esi | 7 => .edi
  | 8 => .r8d | 9 => .r9d | 10 => .r10d | 11 => .r11d
  | 12 => .r12d | 13 => .r13d | 14 => .r14d | _ => .r15d

def gpr16 : Nat → Reg16
  | 0 => .ax | 1 => .cx | 2 => .dx | 3 => .bx
  | 4 => .sp | 5 => .bp | 6 => .si | 7 => .di
  | 8 => .r8w | 9 => .r9w | 10 => .r10w | 11 => .r11w
  | 12 => .r12w | 13 => .r13w | 14 => .r14w | _ => .r15w

def gpr8 : Nat → Reg8
  | 0 => .al | 1 => .cl | 2 => .dl | 3 => .bl
  | 4 => .spl | 5 => .bpl | 6 => .sil | 7 => .dil
  | 8 => .r8l | 9 => .r9l | 10 => .r10l | 11 => .r11l
  | 12 => .r12l | 13 => .r13l | 14 => .r14l | _ => .r15l

def xmm : Nat → Xmm
  | 0 => .xmm0 | 1 => .xmm1 | 2 => .xmm2 | 3 => .xmm3
  | 4 => .xmm4 | 5 => .xmm5 | 6 => .xmm6 | 7 => .xmm7
  | 8 => .xmm8 | 9 => .xmm9 | 10 => .xmm10 | 11 => .xmm11
  | 12 => .xmm12 | 13 => .xmm13 | 14 => .xmm14 | _ => .xmm15

def register (p : DecodePrefixes) (width : Width) (n : Nat) : Option Operand :=
  match width with
  -- Without REX, byte registers 4 to 7 are `ah`, `ch`, `dh` and `bh`.
  | .byte => some (.reg8 (if p.rex != 0 then gpr8 n else match n with
    | 4 => .ah | 5 => .ch | 6 => .dh | 7 => .bh | _ => gpr8 n))
  | .word => some (.reg16 (gpr16 n))
  | .dword => some (.reg32 (gpr32 n))
  | .qword => some (.reg64 (gpr n))

inductive RM where
  | reg (n : Nat)
  | mem (resolve : Rip → Address)

def scalar (p : DecodePrefixes) (width : Width) (rm : RM)
    (next : (Rip → Operand) → Reply) : Reply :=
  match rm with
  | .mem addr => next fun rip => .memory width (addr rip)
  | .reg n => match register p width n with
    | some r => next fun _ => r
    | none => .reject

def displacement (mode : Nat) (addr : Address) (baseAbsent : Bool)
    (next : RM → Reply) : Reply :=
  let size := if mode == 1 then 1 else if mode == 2 || baseAbsent then 4 else 0
  imm size true fun d => next (.mem fun _ => { addr with displacement := d })

def modRM (p : DecodePrefixes) (next : Nat → RM → Reply) : Reply :=
  byte fun m =>
    let mode := m / 64
    let r := m / 8 % 8 + (p.rex / 4 % 2) * 8
    let low := m % 8
    let b := (p.rex % 2) * 8
    -- `lock` needs a memory destination.
    if mode == 3 then if p.fs || p.lock then .reject else next r (.reg (low + b))
    else if low == 4 then byte fun sib =>
      let scale := match sib / 64 with | 0 => Scale.one | 1 => .two | 2 => .four | _ => .eight
      let i := sib / 8 % 8 + (p.rex / 2 % 2) * 8
      let index := if i == 4 then none else some (gpr i)
      let absent := mode == 0 && sib % 8 == 5
      let base := if absent then none else some (gpr (sib % 8 + b))
      displacement mode { base, index, scale, fs := p.fs } absent (next r)
    else if mode == 0 && low == 5 then
      imm 4 true fun d => next r (.mem fun rip => { displacement := (rip + BitVec.ofInt 64 d).toInt, fs := p.fs })
    else displacement mode { base := some (gpr (low + b)), fs := p.fs } false (next r)

def pair (p : DecodePrefixes) (width : Width) (reverse : Bool)
    (op : Operand → Operand → Op) : Reply :=
  modRM p fun r rm => match register p width r with
    | none => .reject
    | some reg => scalar p width rm fun resolve => .done fun rip =>
      if reverse then op reg (resolve rip) else op (resolve rip) reg

def group : Nat → Option BinaryOp
  | 0 => some .add | 1 => some .or | 2 => some .adc | 3 => some .sbb | 4 => some .and
  | 5 => some .sub | 6 => some .xor | 7 => some .cmp | _ => none

def condition : Nat → Option Condition
  | 0 => some .overflow | 1 => some .notOverflow
  | 2 => some .below | 3 => some .aboveOrEqual | 4 => some .equal | 5 => some .notEqual
  | 6 => some .belowOrEqual | 7 => some .above | 8 => some .sign | 9 => some .notSign
  | 12 => some .less | 13 => some .greaterOrEqual | 14 => some .lessOrEqual
  | 15 => some .greater | _ => none

def branch (size : Nat) (op : Rip → Op) : Reply :=
  imm size true fun d => .done fun rip => op (rip + BitVec.ofInt 64 d)

def ordinaryImm (width : Width) (next : Int → Reply) : Reply :=
  imm (min 4 width.bytes) (width == .qword) next

def guard (ok : Bool) (k : Reply) : Reply := if ok then k else .reject
def withOpt (o : Option α) (k : α → Reply) : Reply := match o with | some a => k a | none => .reject

def extended (p : DecodePrefixes) (b : Nat) : Reply :=
  let width := operandWidth p
  guard (!p.lock || b == 0xb0 || b == 0xb1) <|
  if b == 0x1f && !p.rep && !p.repne then
    modRM p fun ext _ => guard (ext % 8 == 0) (.done fun _ => .nop)
  else if b == 0x1e && p.rep then byte fun m => guard (m == 0xfa) (.done fun _ => .nop)
  else guard (!p.segment && !p.addr32 && (!p.repne || b == 0x70)) <|
  if p.rep && b == 0xbc then pair p width true .tzcnt
  else if b == 0x10 || b == 0x11 || b == 0x28 || b == 0x29 || b == 0x6f || b == 0x7f then
    let integer := b == 0x6f || b == 0x7f
    guard (if integer then p.rep != p.word else !p.rep && !p.word) <|
    let aligned := b == 0x28 || b == 0x29 || p.word
    modRM p fun r rm => match rm with
      | .mem addr => .done fun rip =>
        if b == 0x10 || b == 0x28 || b == 0x6f then .loadXmm aligned (xmm r) (addr rip)
        else .storeXmm aligned (addr rip) (xmm r)
      | _ => .reject
  else guard (!p.rep) <|
  if (b == 0x57 && !p.word) || ((b == 0x60 || b == 0xef) && p.word) || (b == 0x70 && (p.word || p.repne)) then
    modRM p fun r rm => match rm with
      | .reg s =>
        let finish operation := DecodeReply.done fun _ => .xmm operation (xmm r) (xmm s)
        if b == 0x57 || b == 0xef then finish .xorps
        else if b == 0x60 then finish .punpcklbw
        else byte fun order => finish (if p.word then .pshufd (.ofNat 8 order) else .pshuflw (.ofNat 8 order))
      | _ => .reject
  else if b == 0x05 then guard (!p.word && !p.fs) (.done fun _ => .syscall)
  else if b == 0xaf then pair p width true fun d s => .imul d s none
  else if b == 0xbd then pair p width true .bsr
  else if b == 0xb0 || b == 0xb1 then pair p (if b == 0xb0 then .byte else width) false .cmpxchg
  else if b == 0xb6 || b == 0xb7 then
    -- A 32-bit destination already clears the upper half: `movzbq` is `movzbl`.
    guard (width != .word) <| modRM p fun r rm =>
      scalar p (if b == 0xb6 then .byte else .word) rm fun s => .done fun rip => .movzx (gpr32 r) (s rip)
  else if b == 0xbe || b == 0xbf then
    guard (b == 0xbe || width != .word) <| modRM p fun r rm => withOpt (register p width r) fun d =>
      scalar p (if b == 0xbe then .byte else .word) rm fun s => .done fun rip => .movsx d (s rip)
  else if b == 0xa3 || b == 0xba then
    modRM p fun r rm => match rm with
      | .reg n => withOpt (register p width n) fun base =>
        if b == 0xa3 then withOpt (register p width r) fun index => .done fun _ => .bt base index
        else guard (r % 8 == 4) <| byte fun index => .done fun _ => .bt base (.immediate index)
      | .mem _ => .reject
  else if p.word && b == 0x6e && !p.rex.testBit 3 then
    modRM p fun r rm => match rm with | .reg s => .done fun _ => .movd (xmm r) (gpr32 s) | _ => .reject
  else withOpt (condition (b % 16)) fun cc => match b / 16 with
    | 4 => pair p width true (.cmovcc cc)
    | 8 => guard (width != .word && !p.fs) (branch 4 (.jcc cc))
    | 9 => modRM p fun _ rm => scalar p .byte rm fun d => .done fun rip => .setcc cc (d rip)
    | _ => .reject

def grouped (p : DecodePrefixes) (b : Nat) : Reply :=
  let w := if b % 2 == 0 then Width.byte else operandWidth p
  modRM p fun field rm =>
    -- REX.R extends registers, but never an opcode extension.
    let ext := field % 8
    if b == 0x8f || (b == 0xff && ext == 6) then
      guard ((b != 0x8f || ext == 0) && operandWidth p != .word) <|
      if b == 0xff then scalar p .qword rm fun source => .done fun rip => .push (source rip)
      else match rm with | .reg n => .done fun _ => .pop (gpr n) | _ => .reject
    else if b == 0xff && (ext == 2 || ext == 4) then
      guard (!p.word) <| scalar p .qword rm fun target =>
        .done fun rip => if ext == 2 then .call (target rip) else .jmp (target rip)
    else if b == 0xf7 && (ext == 4 || ext == 5) && w == .qword then
      match rm with | .reg n => .done fun _ => .mul (ext == 5) (gpr n) | _ => .reject
    else if b == 0xf7 && ext == 6 then
      guard (w != .word) <| scalar p w rm fun source => .done fun rip => .div (source rip)
    else if b == 0xc0 || b == 0xc1 || b ≥ 0xd0 && b ≤ 0xd3 then
      match rm with
      | .reg n =>
        let operation? : Option (Operand → Operand → Op) := match ext with
          | 0 => some (.rotate .rol) | 1 => some (.rotate .ror)
          | 4 => some (.shift .shl) | 5 => some (.shift .shr) | 7 => some (.shift .sar) | _ => none
        withOpt (register p w n) fun d => withOpt operation? fun operation =>
          let finish count := DecodeReply.done fun _ => operation d count
          if b ≥ 0xd2 then finish (.reg8 .cl) else if b ≥ 0xd0 then finish (.immediate 1)
          else byte fun count => finish (.immediate count)
      | _ => .reject
    else scalar p w rm fun d => match b with
      | 0x80 | 0x81 | 0x83 => withOpt (group ext) fun op =>
        let next i := DecodeReply.done fun rip => .binary op (d rip) (.immediate i)
        if b == 0x83 then imm 1 true next else ordinaryImm w next
      | 0xc6 | 0xc7 => guard (ext == 0) <| ordinaryImm w fun i => .done fun rip => .mov (d rip) (.immediate i)
      | 0xf6 | 0xf7 =>
        if ext == 2 then .done fun rip => .not (d rip)
        else if ext == 3 then .done fun rip => .neg (d rip)
        else guard (ext ≤ 1) <| ordinaryImm w fun i => .done fun rip => .binary .test (d rip) (.immediate i)
      | 0xfe | 0xff => guard (ext ≤ 1) (.done fun rip => if ext == 0 then .inc (d rip) else .dec (d rip))
      | _ => .reject

def opcode (p : DecodePrefixes) (b : Nat) : Reply :=
  if b == 0x0f then byte (extended p)
  -- `lock` on an operation with a register source and a memory destination, which it writes.
  else guard (!p.lock || (b < 0x40 && b % 8 < 2 && b / 8 != 7)) <|
  if b == 0x90 && p.rex % 2 == 0 && !p.rep && !p.repne then .done fun _ => .nop
  else guard (!p.repne && !p.segment && !p.addr32) <|
  let width := operandWidth p
  let w := if b % 2 == 0 then Width.byte else width
  if b == 0xa4 || b == 0xa5 || b == 0xaa || b == 0xab then
    guard (!p.fs) (.done fun _ => if b < 0xa8 then .movs w p.rep else .stos w p.rep)
  else guard (!p.rep) <|
  if b < 0x40 then withOpt (group (b / 8)) fun op =>
    if b % 8 < 4 then pair p w (b % 8 ≥ 2) (.binary op)
    else guard (b % 8 < 6 && !p.fs) <|
      ordinaryImm w fun i => .done fun _ => .binary op w.accumulator (.immediate i)
  else if b ≥ 0x50 && b < 0x60 then
    guard (width != .word && !p.fs) <|
    let r := gpr (b % 8 + p.rex % 2 * 8)
    .done fun _ => if b < 0x58 then .push (.reg64 r) else .pop r
  else if b / 16 == 7 then
    guard (width != .word && !p.fs) <| withOpt (condition (b % 16)) fun cc => branch 1 (.jcc cc)
  else if b / 16 == 11 then
    guard (!p.fs) <|
    let size := if b < 0xb8 then Width.byte else width
    withOpt (register p size (b % 8 + p.rex % 2 * 8)) fun d =>
      imm size.bytes false fun i => .done fun _ => .mov d (.immediate i)
  else match b with
    | 0x63 => guard (width == .qword) <| modRM p fun r rm =>
      scalar p .dword rm fun s => .done fun rip => .movsx (.reg64 (gpr r)) (s rip)
    | 0x69 | 0x6b => modRM p fun r rm => withOpt (register p width r) fun d =>
      scalar p width rm fun s =>
        let next i := DecodeReply.done fun rip => .imul d (s rip) (some i)
        if b == 0x6b then imm 1 true next else ordinaryImm width next
    | 0x68 | 0x6a => guard (width != .word && !p.fs) <|
      imm (if b == 0x68 then 4 else 1) true fun i => .done fun _ => .push (.immediate i)
    | 0x84 | 0x85 => pair p w false (.binary .test)
    | 0x98 => guard (width == .qword && !p.fs) (.done fun _ => .movsx (.reg64 .rax) (.reg32 .eax))
    | 0x88 | 0x89 | 0x8a | 0x8b => pair p w (b ≥ 0x8a) .mov
    | 0x8d =>
      -- `lea` computes the offset alone: a segment's base is never added.
      guard (!p.fs) <| modRM p fun r rm => match register p width r, rm with
        | some d, .mem addr => .done fun rip => .lea d (addr rip)
        | _, _ => .reject
    | 0xa0 | 0xa1 | 0xa2 | 0xa3 =>
      imm 8 true fun d => .done fun _ =>
        let mem := Operand.memory w { displacement := d, fs := p.fs }
        if b < 0xa2 then .mov w.accumulator mem else .mov mem w.accumulator
    | 0xa8 | 0xa9 => guard (!p.fs) <|
      ordinaryImm w fun i => .done fun _ => .binary .test w.accumulator (.immediate i)
    | 0xc3 => guard (width != .word && !p.fs) (.done fun _ => .ret)
    | 0xc9 => guard (width != .word && !p.fs) (.done fun _ => .leave)
    | 0xe8 => guard (width != .word && !p.fs) (branch 4 fun t => .call (.immediate t.toNat))
    | 0xe9 => guard (width != .word && !p.fs) (branch 4 fun t => .jmp (.immediate t.toNat))
    | 0xeb => guard (width != .word && !p.fs) (branch 1 fun t => .jmp (.immediate t.toNat))
    | 0x80 | 0x81 | 0x83 | 0x8f | 0xc0 | 0xc1 | 0xc6 | 0xc7
    | 0xd0 | 0xd1 | 0xd2 | 0xd3 | 0xf6 | 0xf7 | 0xfe | 0xff => grouped p b
    | _ => .reject

def scan (p : DecodePrefixes) (b : Nat) : Reply :=
  let noRex := p.rex == 0
  match b with
  | 0x66 => guard (!p.repne && noRex) (.more (.opcode { p with word := true }))
  | 0xf0 => guard (!p.lock && noRex) (.more (.opcode { p with lock := true }))
  | 0xf3 => guard (!p.rep && !p.repne && noRex) (.more (.opcode { p with rep := true }))
  | 0xf2 => guard (!p.rep && !p.repne && !p.word && noRex) (.more (.opcode { p with repne := true }))
  | 0x64 => guard (!p.segment && !p.fs && noRex) (.more (.opcode { p with fs := true }))
  | 0x26 | 0x2e | 0x36 | 0x3e | 0x65 => guard (!p.segment && !p.fs && noRex) (.more (.opcode { p with segment := true }))
  | 0x67 => guard (!p.addr32 && noRex) (.more (.opcode { p with addr32 := true }))
  | _ => if 0x40 ≤ b && b < 0x50 then guard noRex (.more (.opcode { p with rex := b })) else opcode p b
end Decode

def feed : DecodeState → Fin 256 → DecodeReply
  | .opcode p, b => Decode.scan p b.val
  | .byte next, b => next b

def Code.fetch (code : Code) (address : BitVec 64) : Option (Nat × Op) :=
  let rec read : Nat → Nat → DecodeState → Option (Nat × Op)
    | 0, _, _ => none
    | fuel+1, offset, state =>
      match code (address + BitVec.ofNat 64 offset) with
      | none => none
      | some b =>
        match feed state b with
        | .reject => none
        | .done finish => some (offset + 1, finish (address + BitVec.ofNat 64 (offset + 1)))
        | .more next => read fuel (offset + 1) next
  read 15 0 (.opcode {})

end Rivet
