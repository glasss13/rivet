module
public import Rivet.Interpreter.Machine
import all Rivet.Interpreter.Machine
@[expose] public section
namespace Rivet
def validMove (destination source : Operand) : Bool :=
  match destination.width with
  | none => false
  | some width =>
    match destination, source with
    | .memory _ _, .memory _ _ => false
    | .memory .qword _, .immediate value => -(2^31) ≤ value && value < 2^31
    | _, .immediate value => -(2^(width.bits-1)) ≤ value && value < 2^width.bits
    | _, _ => source.width == some width

inductive BinaryOp where
  | add | adc | sub | sbb | cmp | test | and | or | xor
  deriving DecidableEq

def validBinary (operation : BinaryOp) (destination source : Operand) : Bool :=
  validMove destination source &&
    (match destination.width, source with
    | some .qword, .immediate value => -(2^31) ≤ value && value < 2^31
    | _, _ => true) &&
    (match operation, source with | .test, .memory _ _ => false | _, _ => true)

def validConditionalMove (destination source : Operand) : Bool :=
  match destination with
  | .reg16 _ | .reg32 _ | .reg64 _ => source.width == destination.width
  | _ => false

def validImul (destination source : Operand) (immediate : Option Int) : Bool :=
  validConditionalMove destination source &&
    match immediate with
    | none => true
    | some value => validBinary .add destination (.immediate value)

inductive ShiftOp where
  | shl | shr | sar
  deriving DecidableEq

inductive RotateOp where
  | rol | ror
  deriving DecidableEq

def validShift (destination count : Operand) : Bool :=
  (match destination with | .reg8 _ | .reg16 _ | .reg32 _ | .reg64 _ => true | _ => false) &&
    match count with | .immediate _ | .reg8 .cl => true | _ => false

def validCmpxchg (destination source : Operand) : Bool :=
  match source with
  | .reg8 _ | .reg16 _ | .reg32 _ | .reg64 _ => destination.width == source.width
  | _ => false

def validMovsx (destination source : Operand) : Bool :=
  match destination, source.width with
  | .reg16 _, some .byte | .reg32 _, some .byte | .reg32 _, some .word => true
  | .reg64 _, some .byte | .reg64 _, some .word | .reg64 _, some .dword => true
  | _, _ => false

def validBt (base index : Operand) : Bool :=
  (match base with | .reg16 _ | .reg32 _ | .reg64 _ => true | _ => false) &&
    match index with | .immediate _ => true | _ => index.width == base.width

def validLea (destination : Operand) : Bool :=
  match destination with
  | .reg16 _ | .reg32 _ | .reg64 _ => true
  | _ => false

inductive Op where
  | nop
  | movd (destination : Xmm) (source : Reg32)
  | xmm (operation : XmmOp) (destination source : Xmm)
  | loadXmm (aligned : Bool) (destination : Xmm) (source : Address)
  | storeXmm (aligned : Bool) (destination : Address) (source : Xmm)
  | binary (operation : BinaryOp) (destination source : Operand)
  | lea (destination : Operand) (source : Address)
  | movzx (destination : Reg32) (source : Operand)
  | movsx (destination source : Operand)
  | mov (destination source : Operand)
  | shift (operation : ShiftOp) (destination count : Operand)
  | rotate (operation : RotateOp) (destination count : Operand)
  | imul (destination source : Operand) (immediate : Option Int)
  | mul (signed : Bool) (source : Reg)
  | cqo
  | div (source : Operand)
  | idiv (source : Operand)
  | tzcnt (destination source : Operand)
  | bsr (destination source : Operand)
  | bt (base index : Operand)
  | cmpxchg (destination source : Operand)
  | not (destination : Operand)
  | neg (destination : Operand)
  | inc (destination : Operand)
  | dec (destination : Operand)
  | jmp (target : Operand)
  | jcc (condition : Condition) (target : BitVec 64)
  | setcc (condition : Condition) (destination : Operand)
  | cmovcc (condition : Condition) (destination source : Operand)
  | push (source : Operand)
  | pop (destination : Reg)
  | call (target : Operand)
  | ret
  | leave
  | movs (width : Width) (repeated : Bool)
  | stos (width : Width) (repeated : Bool)
  | syscall
  deriving DecidableEq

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
    -- A 32-bit write already zeroes the upper half.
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
    else if b == 0xf7 && (ext == 6 || ext == 7) then
      guard (w != .word) <| scalar p w rm fun source =>
        .done fun rip => if ext == 6 then .div (source rip) else .idiv (source rip)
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
    | 0x99 => guard (width == .qword && !p.fs) (.done fun _ => .cqo)
    | 0x88 | 0x89 | 0x8a | 0x8b => pair p w (b ≥ 0x8a) .mov
    | 0x8d =>
      -- LEA ignores the segment base.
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

structure ArbitraryValues where
  signFlag : Bool
  zeroFlag : Bool
  carryFlag : Bool
  overflowFlag : Bool
  rcx : BitVec 64
  r11 : BitVec 64
  returned : BitVec 64
  bytes : Memory

-- Successful writes make progress on nonempty buffers.
private def writeCount (fs : FileSystem) (fd : BitVec 32) (count : Nat) (returned : BitVec 64) : Bool :=
  returned.toNat ≤ count && returned ≤ 0x7ffff000#64 && (count == 0 || returned != 0#64) &&
    decide (fs.isPipe fd = true → returned.toNat = count)

-- Convert to an array once per read so lookups take constant time.
private def Internal.arrayAt (bytes : Array (Fin 256)) (base : BitVec 64) (rest : Memory) : Memory :=
  fun address => bytes[(address - base).toNat]?.getD (rest address)

private def readCount (available count : Nat) (returned : BitVec 64) (limit := 0x7ffff000#64) : Bool :=
  (returned.toNat ≤ count && returned ≤ limit && returned.toNat ≤ available &&
    (count == 0 || available == 0 || returned != 0#64))

private def next (nextAddress : BitVec 64) (state : MachineState) : MachineState :=
  { state with status := .running nextAddress }
private def BinaryOp.writes : BinaryOp → Bool
  | .cmp | .test => false
  | _ => true

private def BinaryOp.result (operation : BinaryOp) (left right : BitVec width) (carryIn : Bool) : BitVec width :=
  match operation with
  | .add => left + right
  | .adc => left + right + (if carryIn then 1 else 0)
  | .sub | .cmp => left - right
  | .sbb => left - right - (if carryIn then 1 else 0)
  | .and | .test => left &&& right
  | .or => left ||| right
  | .xor => left ^^^ right

private def BinaryOp.carry (operation : BinaryOp) (left right result : BitVec width) (carryIn : Bool) : Bool :=
  match operation with
  | .add => result < left
  | .adc => result < left || (carryIn && result == left)
  | .sub | .cmp => left < right
  | .sbb => left < right || (carryIn && left == right)
  | _ => false

private def BinaryOp.overflow (operation : BinaryOp) (left right result : BitVec width) (carryIn : Bool) : Bool :=
  match operation with
  | .add => left.saddOverflow right
  | .adc => result.toInt != left.toInt + right.toInt + (if carryIn then 1 else 0)
  | .sub | .cmp => left.ssubOverflow right
  | .sbb => result.toInt != left.toInt - right.toInt - (if carryIn then 1 else 0)
  | _ => false

private def MachineState.binary (state : MachineState) (operation : BinaryOp) (destination source : Operand) (nextAddress : BitVec 64) : MachineState :=
  if validBinary operation destination source && state.canRead destination && state.canRead source &&
      (!operation.writes || state.canWrite destination) then
    let width := destination.width.getD .qword
    let left := (state.readOperand64 destination).setWidth width.bits
    let right := (state.readOperand64 source).setWidth width.bits
    let result := operation.result left right state.carryFlag
    let updated := if operation.writes then state.writeOperand64 destination (result.setWidth 64) else state
    next nextAddress { updated with
      zeroFlag := result == 0
      signFlag := result.msb
      carryFlag := operation.carry left right result state.carryFlag
      overflowFlag := operation.overflow left right result state.carryFlag }
  else { state with status := .fault }

private def stepOp (operation : Op) (nextAddress : BitVec 64) (state : MachineState) (choice : ArbitraryValues) : MachineState :=
  match operation with
  | .nop => next nextAddress state
  | .movd destination source =>
    let value := ((state.registers source.parent).setWidth 32).setWidth 128
    next nextAddress { state with xmmRegisters := fun register =>
      if register = destination then value else state.xmmRegisters register }
  | .xmm operation destination source =>
    let value := operation.result (state.xmmRegisters destination) (state.xmmRegisters source)
    next nextAddress { state with xmmRegisters := fun register =>
      if register = destination then value else state.xmmRegisters register }
  | .loadXmm aligned destination source =>
    let address := source.evaluate state.registers
    if aligned && address.toNat % 16 != 0 then { state with status := .fault }
    else if permits state.kernel Access.readable address Internal.xmmBytes then
      let value := readLittleEndian state.memory address Internal.xmmBytes
      next nextAddress { state with
        xmmRegisters := fun register => if register = destination then value else state.xmmRegisters register }
    else { state with status := .fault }
  | .storeXmm aligned destination source =>
    let address := destination.evaluate state.registers
    if aligned && address.toNat % 16 != 0 then { state with status := .fault }
    else if permits state.kernel Access.writable address Internal.xmmBytes then
      let value := state.xmmRegisters source
      next nextAddress { state with memory := state.memory.storeBytes address Internal.xmmBytes (littleEndianAt value address) }
    else { state with status := .fault }
  | .binary operation destination source => state.binary operation destination source nextAddress
  | .shift operation destination count =>
    if validShift destination count then
      let width := destination.width.getD .qword
      let count := ((state.readOperand64 count).setWidth 8).toNat % if width == .qword then 64 else 32
      let value := (state.readOperand64 destination).setWidth width.bits
      let result : BitVec width.bits := match operation with
        | .shl => BitVec.shiftLeft value count
        | .shr => BitVec.ushiftRight value count
        | .sar => value.sshiftRight count
      -- Even a zero-count r32 shift clears the upper half of its parent register.
      let updated := state.writeOperand64 destination (result.setWidth 64)
      if count == 0 then next nextAddress updated else
        next nextAddress { updated with
          -- For counts at least as large as the width, only SAR has a defined carry.
          carryFlag := match operation with
            | .shl => if count < width.bits then value.getLsbD (width.bits - count) else choice.carryFlag
            | .shr => if count < width.bits then value.getLsbD (count - 1) else choice.carryFlag
            | .sar => value.getLsbD (min (count - 1) (width.bits - 1))
          zeroFlag := result.toNat == 0
          signFlag := result.msb
          overflowFlag := if count == 1 then
              match operation with | .shl => result.msb != value.msb | .shr => value.msb | .sar => false
            else choice.overflowFlag }
    else { state with status := .fault }
  | .rotate operation destination count =>
    if validShift destination count then
      let width := destination.width.getD .qword
      let count := ((state.readOperand64 count).setWidth 8).toNat % if width == .qword then 64 else 32
      let value := (state.readOperand64 destination).setWidth width.bits
      let result : BitVec width.bits := match operation with
        | .rol => value.rotateLeft count
        | .ror => value.rotateRight count
      let updated := state.writeOperand64 destination (result.setWidth 64)
      if count == 0 then next nextAddress updated else
        let carry := match operation with | .rol => result.getLsbD 0 | .ror => result.msb
        next nextAddress { updated with
          carryFlag := carry
          overflowFlag := if count == 1 then
              match operation with | .rol => result.msb != carry | .ror => result.msb != result.getMsbD 1
            else choice.overflowFlag }
    else { state with status := .fault }
  | .imul destination source immediate =>
    if validImul destination source immediate && state.canRead source then
      let width := (destination.width.getD .qword).bits
      let sourceValue := (state.readOperand64 source).setWidth width
      let multiplier := match immediate with
        | none => (state.readOperand64 destination).setWidth width
        | some value => BitVec.ofInt width value
      let product := sourceValue.toInt * multiplier.toInt
      let result := sourceValue * multiplier
      next nextAddress { state.writeOperand64 destination (result.setWidth 64) with
        carryFlag := result.toInt != product
        overflowFlag := result.toInt != product
        signFlag := choice.signFlag
        zeroFlag := choice.zeroFlag }
    else { state with status := .fault }
  | .mul signed source =>
    let low := state.registers .rax * state.registers source
    let product := if signed then (state.registers .rax).signExtend 128 * (state.registers source).signExtend 128
      else (state.registers .rax).setWidth 128 * (state.registers source).setWidth 128
    let high := (product >>> 64).setWidth 64
    let wide := if signed then product != low.signExtend 128 else high != 0
    next nextAddress { (state.writeRegister .rax low).writeRegister .rdx high with
      carryFlag := wide
      overflowFlag := wide
      signFlag := choice.signFlag
      zeroFlag := choice.zeroFlag }
  | .cqo => next nextAddress (state.writeRegister .rdx ((state.registers .rax).sshiftRight 63))
  -- The quotient fits exactly when the high half is below the divisor. This also rules out division by zero.
  | .div source =>
    let width := (source.width.getD .qword).bits
    let high := ((state.registers .rdx).setWidth width).toNat
    let divisor := ((state.readOperand64 source).setWidth width).toNat
    if (source.width == some .dword || source.width == some .qword) && state.canRead source &&
        high < divisor then
      let dividend := high * 2^width + ((state.registers .rax).setWidth width).toNat
      next nextAddress { (state.writeRegister .rax (BitVec.ofNat 64 (dividend / divisor))).writeRegister .rdx
          (BitVec.ofNat 64 (dividend % divisor)) with
        carryFlag := choice.carryFlag
        overflowFlag := choice.overflowFlag
        signFlag := choice.signFlag
        zeroFlag := choice.zeroFlag }
    else { state with status := .fault }
  | .idiv source =>
    let width := (source.width.getD .qword).bits
    let high := (state.registers .rdx).setWidth width
    let low := (state.registers .rax).setWidth width
    let dividend := (high.append low).toInt
    let divisor := ((state.readOperand64 source).setWidth width).toInt
    let quotient := dividend.tdiv divisor
    let result := BitVec.ofInt width quotient
    if (source.width == some .dword || source.width == some .qword) && state.canRead source &&
        divisor != 0 && result.toInt == quotient then
      let remainder := BitVec.ofInt width (dividend.tmod divisor)
      next nextAddress { (state.writeRegister .rax (result.setWidth 64)).writeRegister .rdx
          (remainder.setWidth 64) with
        carryFlag := choice.carryFlag
        overflowFlag := choice.overflowFlag
        signFlag := choice.signFlag
        zeroFlag := choice.zeroFlag }
    else { state with status := .fault }
  | .tzcnt destination source =>
    if validConditionalMove destination source && state.canRead source then
      let width := (destination.width.getD .qword).bits
      let value := (state.readOperand64 source).setWidth width
      let result := value.ctz
      next nextAddress { state.writeOperand64 destination (result.setWidth 64) with
        carryFlag := value.toNat == 0
        zeroFlag := result.toNat == 0
        signFlag := choice.signFlag
        overflowFlag := choice.overflowFlag }
    else { state with status := .fault }
  -- Follow AMD for BSR on zero. Even a 32-bit destination keeps all 64 bits.
  | .bsr destination source =>
    if validConditionalMove destination source && state.canRead source then
      let width := (destination.width.getD .qword).bits
      let value := (state.readOperand64 source).setWidth width
      let updated := if value.toNat == 0 then state
        else state.writeOperand64 destination ((BitVec.ofNat width (width - 1 - value.clz.toNat)).setWidth 64)
      next nextAddress { updated with
        zeroFlag := value.toNat == 0
        carryFlag := choice.carryFlag
        signFlag := choice.signFlag
        overflowFlag := choice.overflowFlag }
    else { state with status := .fault }
  | .bt base index =>
    if validBt base index then
      let width := (base.width.getD .qword).bits
      let value := (state.readOperand64 base).setWidth width
      next nextAddress { state with
        carryFlag := value.getLsbD (((state.readOperand64 index).setWidth width).toNat % width)
        signFlag := choice.signFlag
        overflowFlag := choice.overflowFlag }
    else { state with status := .fault }
  -- CMPXCHG writes a memory destination even when the comparison fails.
  | .cmpxchg destination source =>
    if validCmpxchg destination source && state.canRead destination && state.canWrite destination then
      let width := destination.width.getD .qword
      let accumulator := (state.readOperand64 width.accumulator).setWidth width.bits
      let value := (state.readOperand64 destination).setWidth width.bits
      let updated := if accumulator == value then state.writeOperand64 destination (state.readOperand64 source)
        else state.writeOperand64 width.accumulator (value.setWidth 64)
      next nextAddress { updated with
        zeroFlag := accumulator == value
        carryFlag := accumulator < value
        overflowFlag := accumulator.ssubOverflow value
        signFlag := (accumulator - value).msb }
    else { state with status := .fault }
  | .lea destination address =>
    if validLea destination then next nextAddress (state.writeOperand64 destination (address.evaluate state.registers))
    else { state with status := .fault }
  | .movzx destination source =>
    if (source.width == some .byte || source.width == some .word) && state.canRead source then
      next nextAddress (state.writeRegister destination.parent (state.readOperand64 source))
    else { state with status := .fault }
  | .movsx destination source =>
    if validMovsx destination source && state.canRead source then
      let width := (source.width.getD .qword).bits
      next nextAddress (state.writeOperand64 destination (((state.readOperand64 source).setWidth width).signExtend 64))
    else { state with status := .fault }
  | .mov destination source =>
    if validMove destination source && state.canRead source && state.canWrite destination then
      next nextAddress (state.writeOperand64 destination (state.readOperand64 source))
    else { state with status := .fault }
  | .not destination =>
    if state.canRead destination && state.canWrite destination then
      next nextAddress (state.writeOperand64 destination (~~~(state.readOperand64 destination)))
    else { state with status := .fault }
  | .neg destination =>
    if state.canRead destination && state.canWrite destination then
      let width := destination.width.getD .qword
      let value := (state.readOperand64 destination).setWidth width.bits
      let result := 0#width.bits - value
      next nextAddress { state.writeOperand64 destination (result.setWidth 64) with
        zeroFlag := result == 0#width.bits, signFlag := result.msb, carryFlag := 0#width.bits < value,
        overflowFlag := (0#width.bits).ssubOverflow value }
    else { state with status := .fault }
  | .inc destination =>
    if state.canRead destination && state.canWrite destination then
      let width := (destination.width.getD .qword).bits
      let value := (state.readOperand64 destination).setWidth width
      let result := value + 1#width
      next nextAddress { state.writeOperand64 destination (result.setWidth 64) with
        zeroFlag := result.toNat == 0, signFlag := result.msb, overflowFlag := value.saddOverflow 1#width }
    else { state with status := .fault }
  | .dec destination =>
    if state.canRead destination && state.canWrite destination then
      let width := (destination.width.getD .qword).bits
      let value := (state.readOperand64 destination).setWidth width
      let result := value - 1#width
      next nextAddress { state.writeOperand64 destination (result.setWidth 64) with
        zeroFlag := result.toNat == 0, signFlag := result.msb, overflowFlag := value.ssubOverflow 1#width }
    else { state with status := .fault }
  | .jmp target =>
    if target.width.getD .qword == .qword && state.canRead target then
      { state with status := .running (state.readOperand64 target) }
    else { state with status := .fault }
  | .jcc condition target =>
    if condition.holds state then { state with status := .running target } else next nextAddress state
  | .setcc condition destination =>
    if destination.width == some .byte && state.canWrite destination then
      next nextAddress (state.writeOperand64 destination (if condition.holds state then 1 else 0))
    else { state with status := .fault }
  | .cmovcc condition destination source =>
    -- Memory sources are read even when the condition is false. Writing the old
    -- destination through its operand also clears the upper half of r32.
    if validConditionalMove destination source && state.canRead source then
      let value := if condition.holds state then state.readOperand64 source else state.readOperand64 destination
      next nextAddress (state.writeOperand64 destination value)
    else { state with status := .fault }
  | .push source =>
    let pointer := state.registers .rsp - 8#64
    if source.width.getD .qword == .qword && state.canRead source &&
        permits state.kernel Access.writable pointer 8 then
      -- PUSH RSP stores the original pointer.
      next nextAddress ((state.writeMemory pointer .qword (state.readOperand64 source)).writeRegister .rsp pointer)
    else { state with status := .fault }
  | .pop destination =>
    let address := state.registers .rsp
    if permits state.kernel Access.readable address 8 then
      -- POP RSP overwrites the incremented pointer.
      let result := (state.writeRegister .rsp (state.registers .rsp + 8#64)).writeRegister destination
        (readLittleEndian state.memory address 8)
      next nextAddress result
    else { state with status := .fault }
  | .call target =>
    let pointer := state.registers .rsp - 8#64
    if target.width.getD .qword == .qword && state.canRead target then
      if permits state.kernel Access.writable pointer 8 then
        -- CALL [rsp-8] reads the target before the push overwrites it.
        { (state.writeMemory pointer .qword nextAddress).writeRegister .rsp pointer with
          status := .running (state.readOperand64 target) }
      else { state with status := .fault }
    else { state with status := .fault }
  | .ret =>
    let address := state.registers .rsp
    if permits state.kernel Access.readable address 8 then
      { state.writeRegister .rsp (state.registers .rsp + 8#64) with
        status := .running (readLittleEndian state.memory address 8) }
    else { state with status := .fault }
  | .leave =>
    let address := state.registers .rbp
    if permits state.kernel Access.readable address 8 then
      next nextAddress ((state.writeRegister .rsp (address + 8#64)).writeRegister .rbp (readLittleEndian state.memory address 8))
    else { state with status := .fault }
  -- Assume DF is clear. Each REP step executes at most one element, as observed by single-stepping.
  | .movs width repeated =>
    let count := state.registers .rcx
    let source := state.registers .rsi
    let destination := state.registers .rdi
    if repeated && count == 0 then next nextAddress state
    else if permits state.kernel Access.readable source width.bytes &&
        permits state.kernel Access.writable destination width.bytes then
      let moved := ((state.writeMemory destination width (readLittleEndian state.memory source width.bytes)).writeRegister
        .rsi (source + BitVec.ofNat 64 width.bytes)).writeRegister .rdi (destination + BitVec.ofNat 64 width.bytes)
      if !repeated then next nextAddress moved
      else
        let counted := moved.writeRegister .rcx (count - 1)
        if count == 1 then next nextAddress counted else counted
    else { state with status := .fault }
  | .stos width repeated =>
    let count := state.registers .rcx
    let destination := state.registers .rdi
    if repeated && count == 0 then next nextAddress state
    else if permits state.kernel Access.writable destination width.bytes then
      let stored := (state.writeMemory destination width (state.registers .rax)).writeRegister
        .rdi (destination + BitVec.ofNat 64 width.bytes)
      if !repeated then next nextAddress stored
      else
        let counted := stored.writeRegister .rcx (count - 1)
        if count == 1 then next nextAddress counted else counted
    else { state with status := .fault }
  | .syscall =>
    let finish (value : BitVec 64) := next nextAddress
      (((state.writeRegister .rax value).writeRegister .rcx choice.rcx).writeRegister .r11 choice.r11)
    let descriptor := (state.registers .rdi).setWidth 32
    let ebadf := 0xfffffffffffffff7#64
    let ioError := finish (if syscallError choice.returned then choice.returned else 0xfffffffffffffffb#64)
    let queryError (fallback : BitVec 64) :=
      finish (if syscallError choice.returned && choice.returned != ebadf then choice.returned else fallback)
    let invalidArgument := if syscallError choice.returned then choice.returned else 0xffffffffffffffea#64
    -- exit_group
    if state.registers .rax == 231#64 then { state with status := .exited ((state.registers .rdi).setWidth 8) }
    -- write faults on inaccessible buffers, even when Linux could return a short count.
    else if state.registers .rax == 1#64 then
      let buffer := state.registers .rsi
      let count := state.registers .rdx
      if !state.files.writable descriptor then
        finish ebadf
      else if !state.files.writeReady descriptor count.toNat then { state with status := .fault }
      else if permits state.kernel Access.readable buffer count.toNat then
        if writeCount state.files descriptor count.toNat choice.returned then
          { finish choice.returned with
            files := state.files.put descriptor (readSlice state.memory buffer choice.returned.toNat) }
        else ioError
      else { state with status := .fault }
    -- read
    else if state.registers .rax == 0#64 then
      let buffer := state.registers .rsi
      let count := state.registers .rdx
      if !state.files.readable descriptor then
        finish ebadf
      else if !state.files.readReady descriptor count.toNat then { state with status := .fault }
      else if permits state.kernel Access.writable buffer count.toNat then
        let unread := state.files.unread descriptor
        if readCount unread.length count.toNat choice.returned then
          let bytes := unread.take choice.returned.toNat
          { finish choice.returned with
            memory := state.memory.storeBytes buffer count.toNat (Internal.arrayAt bytes.toArray buffer state.memory)
            files := state.files.consume descriptor choice.returned.toNat }
        else ioError
      else { state with status := .fault }
    -- mmap accepts private anonymous mappings (0x22) with optional MAP_FIXED (0x32).
    else if state.registers .rax == 9#64 then
      match Access.ofProtection (state.registers .rdx) with
      | some access =>
        let fixed := state.registers .r10 == 0x32#64
        if state.registers .r10 == 0x22#64 || fixed then
          let base := state.registers .rdi
          let size := ((state.registers .rsi).toNat + 4095) / 4096 * 4096
          let offset := state.registers .r9
          if fixed && mmapFits size offset base &&
              !permits state.kernel (fun access => !access.executable) base size then
            { state with status := .fault }
          else
            let returned :=
              if mmapReturns state.kernel fixed base size offset choice.returned then
                choice.returned
              else if size == 0 || (offset &&& 4095#64) != 0#64 || fixed && !mmapFits size offset base then
                0xffffffffffffffea#64
              else 0xfffffffffffffff4#64
            if 0xfffffffffffff001#64 ≤ returned then
              finish returned
            else
              { finish returned with
                memory := state.memory.storeBytes returned size (fun _ => 0)
                kernel := state.kernel.setAccess returned size access }
        else { state with status := .fault }
      | none => { state with status := .fault }
    -- Restrict mprotect to one page. Linux can partially apply it before reporting an error.
    else if state.registers .rax == 10#64 then
      match Access.ofProtection (state.registers .rdx) with
      | some access =>
        let base := state.registers .rdi
        let size := ((state.registers .rsi).toNat + 4095) / 4096 * 4096
        if base.toNat % 4096 != 0 then
          finish invalidArgument
        else if size == 0 then
          finish 0#64
        else if size == 4096 &&
            permits state.kernel (fun access => access.mapped && !access.executable) base 4096 then
          let returned := if choice.returned == 0#64 || syscallError choice.returned then
              choice.returned
            else 0xfffffffffffffff4#64
          if returned == 0#64 then
            { finish 0#64 with
              kernel := state.kernel.setAccess base 4096 access }
          else finish returned
        else { state with status := .fault }
      | none => { state with status := .fault }
    -- munmap
    else if state.registers .rax == 11#64 then
      let base := state.registers .rdi
      let size := ((state.registers .rsi).toNat + 4095) / 4096 * 4096
      if base.toNat % 4096 != 0 || size == 0 || base.toNat + size > 2^63 then
        finish invalidArgument
      else if permits state.kernel (fun access => !access.executable) base size then
        let returned := if choice.returned == 0#64 || syscallError choice.returned then
            choice.returned
          else 0xfffffffffffffff4#64
        if returned == 0#64 then
          { finish 0#64 with
            kernel := state.kernel.setAccess base size .unmapped }
        else finish returned
      else { state with status := .fault }
    -- brk can zero released pages because they remain inaccessible until remapped.
    else if state.registers .rax == 12#64 then
      let target := state.registers .rdi
      let current := state.kernel.programBreak
      let oldPage := (current.toNat + 4095) / 4096 * 4096
      let newPage := (target.toNat + 4095) / 4096 * 4096
      let grows := oldPage ≤ newPage
      let base := BitVec.ofNat 64 (min oldPage newPage)
      let size := max oldPage newPage - min oldPage newPage
      if state.kernel.breakStart ≤ target && newPage ≤ 2^63 && choice.returned == target &&
          if grows then permits state.kernel (· == .unmapped) base size
          else oldPage ≤ 2^63 && permits state.kernel (fun access => !access.executable) base size then
        { finish target with
          memory := state.memory.storeBytes base size (fun _ => 0)
          kernel := (state.kernel.setBreak target).setAccess base size (if grows then .readWrite else .unmapped) }
      else finish current
    -- arch_prctl supports only ARCH_SET_FS.
    else if state.registers .rax == 158#64 then
      if state.registers .rdi == 0x1002#64 && state.registers .rsi < 0x7ffffffff000#64 then
        (finish 0#64).writeRegister .fsBase (state.registers .rsi)
      else { state with status := .fault }
    -- set_tid_address omits exit-time clearing.
    else if state.registers .rax == 218#64 then
      finish state.kernel.tid
    -- ioctl supports only TIOCGWINSZ.
    else if state.registers .rax == 16#64 then
      if !(state.files.descriptors descriptor).isSome then
        finish ebadf
      else if (state.registers .rsi).setWidth 32 == 0x5413#32 &&
          permits state.kernel Access.writable (state.registers .rdx) 8 then
        let returned := if choice.returned == 0#64 || syscallError choice.returned then
            choice.returned
          else 0xffffffffffffffe7#64
        if returned == 0#64 then
          { finish 0#64 with
            memory := state.memory.storeBytes (state.registers .rdx) 8 choice.bytes }
        else finish returned
      else { state with status := .fault }
    -- writev and readv can fail while importing the vector, before the access mode check.
    else if state.registers .rax == 20#64 then
      let iov := state.registers .rsi
      let count := (state.registers .rdx).toNat
      let slices := iovecs state.memory iov count
      if !(state.files.descriptors descriptor).isSome then
        finish ebadf
      else if count ≤ 1024 && permits state.kernel Access.readable iov (16 * count) &&
          slices.all fun slice => permits state.kernel Access.readable slice.1 slice.2 then
        let total := (slices.map Prod.snd).sum
        if !state.files.writeReady descriptor total then { state with status := .fault }
        else if state.files.writable descriptor && writeCount state.files descriptor total choice.returned then
          { finish choice.returned with
            files := state.files.put descriptor (readSlices state.memory slices choice.returned.toNat) }
        else ioError
      else { state with status := .fault }
    -- readv
    else if state.registers .rax == 19#64 then
      let iov := state.registers .rsi
      let count := (state.registers .rdx).toNat
      let slices := iovecs state.memory iov count
      if !(state.files.descriptors descriptor).isSome then
        finish ebadf
      else if count ≤ 1024 && permits state.kernel Access.readable iov (16 * count) &&
          slices.all fun slice => permits state.kernel Access.writable slice.1 slice.2 then
        let total := (slices.map Prod.snd).sum
        let unread := state.files.unread descriptor
        if !state.files.readReady descriptor total then { state with status := .fault }
        else if state.files.readable descriptor && readCount unread.length total choice.returned then
          let bytes := unread.take choice.returned.toNat
          { finish choice.returned with
            memory := storeSlices state.memory bytes slices
            files := state.files.consume descriptor choice.returned.toNat }
        else ioError
      else { state with status := .fault }
    -- lseek
    else if state.registers .rax == 8#64 then
      let whence := (state.registers .rdx).setWidth 32
      if !(state.files.descriptors descriptor).isSome then
        finish ebadf
      else if whence ≤ 2#32 then
        match state.files.seek descriptor (state.registers .rsi).toInt whence with
        | some position =>
          if choice.returned == BitVec.ofNat 64 position then
            { finish choice.returned with files := state.files.setPosition descriptor position }
          else ioError
        | none => finish (if syscallError choice.returned then choice.returned else 0xffffffffffffffe3#64)
      else { state with status := .fault }
    -- sched_getaffinity must allow at least one CPU for the running thread.
    else if state.registers .rax == 204#64 then
      let size := (state.registers .rsi).toNat
      let mask := state.registers .rdx
      if state.registers .rdi == 0#64 && permits state.kernel Access.writable mask size then
        let written := (readSlice choice.bytes mask size).take choice.returned.toNat
        if choice.returned.toNat ≤ size && written.any (· != 0) then
          { finish choice.returned with
            memory := state.memory.storeBytes mask size (bytesAt written mask state.memory) }
        else
          finish invalidArgument
      else { state with status := .fault }
    -- close releases the descriptor even on a late I/O error.
    else if state.registers .rax == 3#64 then
      let returned := if (state.files.descriptors descriptor).isNone then ebadf
        else if choice.returned == 0#64 || (syscallError choice.returned && choice.returned != ebadf)
          then choice.returned else 0xfffffffffffffffb#64
      { finish returned with files := state.files.close descriptor }
    -- open accepts O_RDONLY with optional O_LARGEFILE.
    else if state.registers .rax == 2#64 then
      let pointer := state.registers .rdi
      let flags := (state.registers .rsi).setWidth 32
      let path := readPath state.memory pointer
      if (flags = 0#32 ∨ flags = 0x8000#32) ∧
          permits state.kernel Access.readable pointer (min (path.length + 1) 4096) = true then
        let failed := finish (if syscallError choice.returned then choice.returned else 0xfffffffffffffffe#64)
        match state.files.names path with
        | none => failed
        | some _ =>
          let fd := choice.returned.setWidth 32
          if path ≠ [] ∧ path.length < 4096 ∧
              choice.returned < 0x80000000#64 ∧ state.files.descriptors fd = none ∧
              ∀ i < fd.toNat, state.files.descriptors (BitVec.ofNat 32 i) ≠ none then
            { finish choice.returned with
              files := state.files.openFile fd path }
          else failed
      else { state with status := .fault }
    else if state.registers .rax == 5#64 then
      let buffer := state.registers .rsi
      if state.files.descriptors descriptor = none then
        finish ebadf
      else if permits state.kernel Access.writable buffer 144 then
        if choice.returned == 0#64 && state.files.matchesStat descriptor buffer choice.bytes then
          { finish 0#64 with memory := state.memory.storeBytes buffer 144 choice.bytes }
        else queryError 0xfffffffffffffffb#64
      else { state with status := .fault }
    else if state.registers .rax == 22#64 then
      let buffer := state.registers .rdi
      let reader := readLittleEndian choice.bytes buffer 4
      let writer := readLittleEndian choice.bytes (buffer + 4#64) 4
      if permits state.kernel Access.writable buffer 8 then
        if choice.returned == 0#64 && reader < 0x80000000#32 && writer < 0x80000000#32 &&
            reader != writer && (state.files.descriptors reader).isNone && (state.files.descriptors writer).isNone then
          { finish 0#64 with
            memory := state.memory.storeBytes buffer 8 (littleEndianAt (writer ++ reader) buffer)
            files := state.files.newPipe reader writer }
        else ioError
      else { state with status := .fault }
    else if state.registers .rax == 72#64 then
      let command := (state.registers .rsi).setWidth 32
      let arg := (state.registers .rdx).setWidth 32
      if command = 1#32 ∨ command = 3#32 ∨ command = 1031#32 ∨ command = 1032#32 then
        if state.files.descriptors descriptor = none then finish ebadf
        else if state.files.matchesFcntl descriptor command arg choice.returned then finish choice.returned
        else if syscallError choice.returned &&
            decide (choice.returned = ebadf → command = 1031#32 ∨ command = 1032#32) then finish choice.returned
        else finish 0xfffffffffffffffb#64
      else { state with status := .fault }
    else if state.registers .rax == 275#64 then
      let target := (state.registers .rdx).setWidth 32
      let count := (state.registers .r8).toNat
      if state.registers .rsi = 0#64 ∧ state.registers .r10 = 0#64 ∧ (state.registers .r9).setWidth 32 = 0#32 ∧
          (count == 0 || state.files.isPipe descriptor || state.files.isPipe target) ∧
          state.files.readReady descriptor count ∧ state.files.writeReady target count (splice := true) then
        let unread := state.files.unread descriptor
        if (count == 0 || (state.files.readable descriptor && state.files.writable target)) &&
            readCount unread.length count choice.returned then
          let n := choice.returned.toNat
          { finish choice.returned with files := (state.files.consume descriptor n).put target (unread.take n) }
        else ioError
      else { state with status := .fault }
    else if state.registers .rax == 326#64 then
      let target := (state.registers .rdx).setWidth 32
      let count := (state.registers .r8).toNat
      if state.registers .rsi = 0#64 ∧ state.registers .r10 = 0#64 ∧ (state.registers .r9).setWidth 32 = 0#32 ∧
          state.files.distinctRegular descriptor target then
        let unread := state.files.unread descriptor
        if state.files.readable descriptor && state.files.writable target &&
            readCount unread.length count choice.returned 0x7fffffffffffffff#64 then
          let n := choice.returned.toNat
          { finish choice.returned with files := (state.files.consume descriptor n).put target (unread.take n) }
        else ioError
      else { state with status := .fault }
    -- fadvise64
    else if state.registers .rax == 221#64 then
      if state.files.descriptors descriptor = none then finish ebadf
      else if choice.returned = 0#64 ∧ 0 ≤ (state.registers .rdx).toInt ∧
          (state.registers .r10).setWidth 32 ≤ 5#32 then finish 0#64
      else queryError 0xffffffffffffffea#64
    -- clock_gettime supports CLOCK_REALTIME through CLOCK_BOOTTIME.
    else if state.registers .rax == 228#64 then
      let time := state.registers .rsi
      if (state.registers .rdi).setWidth 32 ≤ 7#32 && permits state.kernel Access.writable time 16 then
        let bytes := if (readLittleEndian choice.bytes (time + 8#64) 8).toNat < 1000000000 then choice.bytes
          else fun _ => 0
        { finish 0#64 with
          memory := state.memory.storeBytes time 16 bytes }
      else { state with status := .fault }
    else { state with status := .fault }

@[no_expose] def step (state : MachineState) (choice : ArbitraryValues) : MachineState :=
  match state.status with
  | .running address => match state.code.fetch address with
    | some (length, operation) => stepOp operation (address + BitVec.ofNat 64 length) state choice
    | none => { state with status := .fault }
  | _ => state

end Rivet
