The pinned source is [Anthropic Rattle, x86-model at 3237c149](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56/x86-model). The Apache 2.0 license and notices are included here.

* X86 and X86User contain the Lean modules needed by Rivet. The XED symlinks are materialized. The setns binder in X86User/Linux/External/Special.lean was renamed for Lean 4.37. Two proof files have whitespace cleanup.
* X86Proof contains the lower-level modules from X86Demo/ProofInfra and X86Demo/Output with import paths adjusted. The local Lake package supplies root modules.
* Rivet/Machine adapts the program, syscall, slot, startup and execution proofs. The evaluator, CPU semantics and Linux syscall definitions stay upstream.
* crates/rivet-check/X86Run takes Chip, Setup and Pick from x86-run. Processor reads CPUID leaves captured by the Rust tracer. The checker supplies native choices and external replies to X86User.Interp.next. Its trace adapter and the native tracer are outside the proof.
