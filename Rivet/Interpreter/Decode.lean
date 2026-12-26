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

def xmm : Nat → Xmm
  | 0 => .xmm0 | 1 => .xmm1 | 2 => .xmm2 | 3 => .xmm3
  | 4 => .xmm4 | 5 => .xmm5 | 6 => .xmm6 | 7 => .xmm7
  | 8 => .xmm8 | 9 => .xmm9 | 10 => .xmm10 | 11 => .xmm11
  | 12 => .xmm12 | 13 => .xmm13 | 14 => .xmm14 | _ => .xmm15

def register (p : DecodePrefixes) (width : Width) (n : Nat) : Operand :=
  -- Without REX, byte registers 4 to 7 are `ah`, `ch`, `dh` and `bh`.
  if width == .byte && p.rex == 0 && n ≥ 4 then .highByte (gpr (n - 4)) else .register (gpr n)

inductive RM where
  | reg (n : Nat)
  | mem (resolve : Rip → Address)

def operand (p : DecodePrefixes) (width : Width) (rm : RM) (rip : Rip) : Operand :=
  match rm with
  | .mem addr => .memory (addr rip)
  | .reg n => register p width n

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
    (op : Width → Operand → Operand → Op) : Reply :=
  modRM p fun r rm => .done fun rip =>
    if reverse then op width (register p width r) (operand p width rm rip)
    else op width (operand p width rm rip) (register p width r)

def load (p : DecodePrefixes) (width : Width) (op : Width → Reg → Operand → Op) : Reply :=
  modRM p fun r rm => .done fun rip => op width (gpr r) (operand p width rm rip)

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
  if p.rep && b == 0xbc then load p width .tzcnt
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
  else if b == 0xaf then load p width fun w d s => .imul w d s none
  else if b == 0xbd then load p width .bsr
  else if b == 0xb0 || b == 0xb1 then pair p (if b == 0xb0 then .byte else width) false .cmpxchg
  else if b == 0xb6 || b == 0xb7 then
    -- A 32-bit write already zeroes the upper half.
    let size := if b == 0xb6 then Width.byte else .word
    guard (width != .word) <| modRM p fun r rm => .done fun rip => .movzx (gpr r) size (operand p size rm rip)
  else if b == 0xbe || b == 0xbf then
    let size := if b == 0xbe then Width.byte else .word
    guard (b == 0xbe || width != .word) <|
      modRM p fun r rm => .done fun rip => .movsx width (gpr r) size (operand p size rm rip)
  else if b == 0xa3 || b == 0xba then
    modRM p fun r rm => match rm with
      | .reg n =>
        if b == 0xa3 then .done fun _ => .bt width (gpr n) (.register (gpr r))
        else guard (r % 8 == 4) <| byte fun index => .done fun _ => .bt width (gpr n) (.immediate index)
      | .mem _ => .reject
  else if p.word && b == 0x6e && !p.rex.testBit 3 then
    modRM p fun r rm => match rm with | .reg s => .done fun _ => .movd (xmm r) (gpr s) | _ => .reject
  else withOpt (condition (b % 16)) fun cc => match b / 16 with
    | 4 => load p width (.cmovcc cc)
    | 8 => guard (width != .word && !p.fs) (branch 4 (.jcc cc))
    | 9 => modRM p fun _ rm => .done fun rip => .setcc cc (operand p .byte rm rip)
    | _ => .reject

def grouped (p : DecodePrefixes) (b : Nat) : Reply :=
  let w := if b % 2 == 0 then Width.byte else operandWidth p
  modRM p fun field rm =>
    -- REX.R extends registers, but never an opcode extension.
    let ext := field % 8
    if b == 0x8f || (b == 0xff && ext == 6) then
      guard ((b != 0x8f || ext == 0) && operandWidth p != .word) <|
      if b == 0xff then .done fun rip => .push (operand p .qword rm rip)
      else match rm with | .reg n => .done fun _ => .pop (gpr n) | _ => .reject
    else if b == 0xff && (ext == 2 || ext == 4) then
      guard (!p.word) <| .done fun rip =>
        let target := operand p .qword rm rip
        if ext == 2 then .call target else .jmp target
    else if b == 0xf7 && (ext == 4 || ext == 5) && w == .qword then
      match rm with | .reg n => .done fun _ => .mul (ext == 5) (gpr n) | _ => .reject
    else if b == 0xf7 && (ext == 6 || ext == 7) then
      guard (w != .word) <| .done fun rip =>
        let source := operand p w rm rip
        if ext == 6 then .div w source else .idiv w source
    else if b == 0xc0 || b == 0xc1 || b ≥ 0xd0 && b ≤ 0xd3 then
      match rm with
      | .reg n =>
        let operation? : Option (Width → Operand → Operand → Op) := match ext with
          | 0 => some (.rotate .rol) | 1 => some (.rotate .ror)
          | 4 => some (.shift .shl) | 5 => some (.shift .shr) | 7 => some (.shift .sar) | _ => none
        withOpt operation? fun operation =>
          let finish count := DecodeReply.done fun _ => operation w (register p w n) count
          if b ≥ 0xd2 then finish (.register .rcx) else if b ≥ 0xd0 then finish (.immediate 1)
          else byte fun count => finish (.immediate count)
      | _ => .reject
    else
      let d := operand p w rm
      match b with
      | 0x80 | 0x81 | 0x83 => withOpt (group ext) fun op =>
        let next i := DecodeReply.done fun rip => .binary op w (d rip) (.immediate i)
        if b == 0x83 then imm 1 true next else ordinaryImm w next
      | 0xc6 | 0xc7 => guard (ext == 0) <| ordinaryImm w fun i => .done fun rip => .mov w (d rip) (.immediate i)
      | 0xf6 | 0xf7 =>
        if ext == 2 then .done fun rip => .not w (d rip)
        else if ext == 3 then .done fun rip => .neg w (d rip)
        else guard (ext ≤ 1) <| ordinaryImm w fun i => .done fun rip => .binary .test w (d rip) (.immediate i)
      | 0xfe | 0xff => guard (ext ≤ 1) (.done fun rip => if ext == 0 then .inc w (d rip) else .dec w (d rip))
      | _ => .reject

def opcode (p : DecodePrefixes) (b : Nat) : Reply :=
  let lockableBinary := b < 0x40 && b % 8 < 2 && b / 8 != 7
  if b == 0x0f then byte (extended p)
  else guard (!p.lock || lockableBinary) <|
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
      ordinaryImm w fun i => .done fun _ => .binary op w (.register .rax) (.immediate i)
  else if b ≥ 0x50 && b < 0x60 then
    guard (width != .word && !p.fs) <|
    let r := gpr (b % 8 + p.rex % 2 * 8)
    .done fun _ => if b < 0x58 then .push (.register r) else .pop r
  else if b / 16 == 7 then
    guard (width != .word && !p.fs) <| withOpt (condition (b % 16)) fun cc => branch 1 (.jcc cc)
  else if b / 16 == 11 then
    guard (!p.fs) <|
    let size := if b < 0xb8 then Width.byte else width
    imm size.bytes false fun i => .done fun _ =>
      .mov size (register p size (b % 8 + p.rex % 2 * 8)) (.immediate i)
  else match b with
    | 0x63 => guard (width == .qword) <|
      modRM p fun r rm => .done fun rip => .movsx .qword (gpr r) .dword (operand p .dword rm rip)
    | 0x69 | 0x6b => modRM p fun r rm =>
      let next i := DecodeReply.done fun rip => .imul width (gpr r) (operand p width rm rip) (some i)
      if b == 0x6b then imm 1 true next else ordinaryImm width next
    | 0x68 | 0x6a => guard (width != .word && !p.fs) <|
      imm (if b == 0x68 then 4 else 1) true fun i => .done fun _ => .push (.immediate i)
    | 0x84 | 0x85 => pair p w false (.binary .test)
    | 0x98 => guard (width == .qword && !p.fs) (.done fun _ => .movsx .qword .rax .dword (.register .rax))
    | 0x99 => guard (width == .qword && !p.fs) (.done fun _ => .cqo)
    | 0x88 | 0x89 | 0x8a | 0x8b => pair p w (b ≥ 0x8a) .mov
    | 0x8d =>
      -- LEA ignores the segment base.
      guard (!p.fs) <| modRM p fun r rm => match rm with
        | .mem addr => .done fun rip => .lea width (gpr r) (addr rip)
        | _ => .reject
    | 0xa0 | 0xa1 | 0xa2 | 0xa3 =>
      imm 8 true fun d => .done fun _ =>
        let mem := Operand.memory { displacement := d, fs := p.fs }
        if b < 0xa2 then .mov w (.register .rax) mem else .mov w mem (.register .rax)
    | 0xa8 | 0xa9 => guard (!p.fs) <|
      ordinaryImm w fun i => .done fun _ => .binary .test w (.register .rax) (.immediate i)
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
