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

inductive Condition where
  | equal | notEqual | below | aboveOrEqual | belowOrEqual | above | sign | notSign
  | less | greaterOrEqual | lessOrEqual | greater | overflow | notOverflow
  deriving DecidableEq

end Rivet
