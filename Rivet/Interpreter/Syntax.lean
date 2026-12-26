module
@[expose] public section
namespace Rivet
inductive Reg where
  | rax | rbx | rcx | rdx | rsi | rdi | rbp | rsp
  | r8 | r9 | r10 | r11 | r12 | r13 | r14 | r15
  | fsBase
  deriving DecidableEq

inductive Xmm where
  | xmm0 | xmm1 | xmm2 | xmm3 | xmm4 | xmm5 | xmm6 | xmm7
  | xmm8 | xmm9 | xmm10 | xmm11 | xmm12 | xmm13 | xmm14 | xmm15
  deriving DecidableEq

abbrev Internal.xmmBytes : Nat := 16

inductive XmmOp where
  | xorps | punpcklbw | pshufd (order : BitVec 8) | pshuflw (order : BitVec 8)
  deriving DecidableEq

inductive Width where
  | byte | word | dword | qword
  deriving DecidableEq

@[simp] abbrev Width.bytes : Width → Nat
  | .byte => 1 | .word => 2 | .dword => 4 | .qword => 8

@[simp] abbrev Width.bits : Width → Nat
  | .byte => 8 | .word => 16 | .dword => 32 | .qword => 64

inductive Scale where
  | one | two | four | eight
  deriving DecidableEq

def Scale.value : Scale → Nat
  | .one => 1 | .two => 2 | .four => 4 | .eight => 8

structure Address where
  base : Option Reg := none
  index : Option Reg := none
  scale : Scale := .one
  displacement : Int := 0
  fs : Bool := false
  deriving DecidableEq

-- The instruction, not the operand, decides how many bytes are used.
inductive Operand where
  | register (register : Reg)
  -- `ah`, `bh`, `ch` and `dh`
  | highByte (register : Reg)
  | memory (address : Address)
  | immediate (value : Int)
  deriving DecidableEq

inductive BinaryOp where
  | add | adc | sub | sbb | cmp | test | and | or | xor
  deriving DecidableEq

inductive Condition where
  | equal | notEqual | below | aboveOrEqual | belowOrEqual | above | sign | notSign
  | less | greaterOrEqual | lessOrEqual | greater | overflow | notOverflow
  deriving DecidableEq

inductive ShiftOp where
  | shl | shr | sar
  deriving DecidableEq

inductive RotateOp where
  | rol | ror
  deriving DecidableEq

inductive Op where
  | nop
  | movd (destination : Xmm) (source : Reg)
  | xmm (operation : XmmOp) (destination source : Xmm)
  | loadXmm (aligned : Bool) (destination : Xmm) (source : Address)
  | storeXmm (aligned : Bool) (destination : Address) (source : Xmm)
  | binary (operation : BinaryOp) (width : Width) (destination source : Operand)
  | lea (width : Width) (destination : Reg) (source : Address)
  | movzx (destination : Reg) (size : Width) (source : Operand)
  | movsx (width : Width) (destination : Reg) (size : Width) (source : Operand)
  | mov (width : Width) (destination source : Operand)
  | shift (operation : ShiftOp) (width : Width) (destination count : Operand)
  | rotate (operation : RotateOp) (width : Width) (destination count : Operand)
  | imul (width : Width) (destination : Reg) (source : Operand) (immediate : Option Int)
  | mul (signed : Bool) (source : Reg)
  | cqo
  | div (width : Width) (source : Operand)
  | idiv (width : Width) (source : Operand)
  | tzcnt (width : Width) (destination : Reg) (source : Operand)
  | bsr (width : Width) (destination : Reg) (source : Operand)
  | bt (width : Width) (base : Reg) (index : Operand)
  | cmpxchg (width : Width) (destination source : Operand)
  | not (width : Width) (destination : Operand)
  | neg (width : Width) (destination : Operand)
  | inc (width : Width) (destination : Operand)
  | dec (width : Width) (destination : Operand)
  | jmp (target : Operand)
  | jcc (condition : Condition) (target : BitVec 64)
  | setcc (condition : Condition) (destination : Operand)
  | cmovcc (condition : Condition) (width : Width) (destination : Reg) (source : Operand)
  | push (source : Operand)
  | pop (destination : Reg)
  | call (target : Operand)
  | ret
  | leave
  | movs (width : Width) (repeated : Bool)
  | stos (width : Width) (repeated : Bool)
  | syscall
  deriving DecidableEq

end Rivet
