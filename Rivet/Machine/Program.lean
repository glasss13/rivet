-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Adapted for Rivet to track FS and vector state and make descriptor constraints local.
module

public import X86User.Linux.Kernel
public import X86Proof.Output
public import X86Proof.Bytes
public import X86Proof.Follows
public import X86Proof.Sem

/-! One-thread programs of integer instructions and system calls on Linux. Their proofs do not
mention paging or interrupts. -/

@[expose] public section
namespace X86.User.Linux
variable {σ ω : Type}

abbrev Scope.linux (scope : Scope) : Kernel interface State := kernel .any scope

structure Visible extends IntRegs where
  fsBase : U64
  vec : Table VReg (Bits 512)

def visible (u : UserRegs) : Visible := ⟨intRegs u, u.fs.base, u.vec⟩

def Visible.updates (env : WpEnv) (i : Instr) (a : Visible) (x : InstrState)
    (Q : Visible → Contents → Prop) : Prop :=
  ∀ r, Ordinary env.config r → visible r.user = a → env.Runs i.dispatch r x fun _ r' y =>
    y.saved = x.saved ∧ ∃ b vec, r' = {withIntRegs r b with vec := vec} ∧ Q {a with toIntRegs := b, vec := vec} y.mem

def Visible.computes (env : WpEnv) (i : Instr) (a : Visible) (x : InstrState)
    (Q : IntRegs → Contents → Prop) : Prop :=
  ∀ r, Ordinary env.config r → visible r.user = a → env.Runs i.dispatch r x fun _ r' y =>
    y.saved = x.saved ∧ ∃ b, r' = withIntRegs r b ∧ Q b y.mem

structure Program (σ : Type) where
  scope : Scope
  At : σ → Visible → View interface State → Prop
  Next : σ → σ → Prop

/-- Nothing is known of the file. -/
def State.Inherits (x : State) (i n : Nat) : Prop :=
  ((x.since i x.fds).fdInfo n).kind = none ∧ ((x.since i x.fds).fdInfo n).access = none
    ∧ x.openFiles.names.get n = none ∧ x.tasks.length = 1

structure State.PrivateExit (x : State) (i : Nat) : Prop where
  alone : x.alone
  files : x.files = []
  shared : x.shared = .const false
  cache : x.pageCache = []
  prompt : x.endsLate = false
  child : x.inVfork = false
  robust : (x.task i).robustList = 0#64
  thread : (x.task i).thread = i

structure State.Plain (x : State) (i : Nat) : Prop where
  single : x.tasks.length = 1
  alive : x.groupExit = none
  going : x.stopped = false
  privateExit : x.PrivateExit i
  noSequences : (x.task i).rseq = 0#64
  held : ∀ g, g ∈ x.pending → sigismember (x.task i).blocked g.signo
  own : x.tasks = [x.task i]
  uncut : (x.task i).sigpending = false
  unwoken : x.spuriouslyWoken = []
  root : x.isRoot
  unread : x.readings = []

variable (subset : InstrSet) (h : UserConfig) (f : Footprint) (W : World interface ω)
    (goal : TraceSpec interface)
  (i : Nat) (p : Program σ)

def Program.plan : Spec interface State σ where
  Inv x u v := Plain u ∧ v.kernel.Plain i ∧ p.At x (visible u) v
  Next := p.Next

def Program.After (x : σ) (a : Visible) (v : View interface State) : Prop :=
  ∃ y, p.Next x y ∧ p.At y a v

/-- The bytes at RIP are this instruction of the subset, and `after` follows them. -/
structure Fetches (a : IntRegs) (v : View interface State) (bytes : List Byte) (insn : Instr)
    (after : U64) : Prop where
  code : PointsTo v.kernel.space f v.mem .execute a.rip.toNat bytes
  low : a.rip.toNat + bytes.length ≤ 2 ^ 47
  decodes : ∀ j, Decodes (h.cfg.cpu j) bytes insn
  next : a.rip + Bits.ofNat 64 bytes.length = after
  inSubset : ∀ r, Ordinary h r → intRegs r.user = a → subset r bytes (some insn)

inductive Program.Steps (x : σ) (a : Visible) (v : View interface State) : Prop
  | compute {bytes : List Byte} {insn : Instr} {next : U64}
      (fetches : Fetches subset h f a.toIntRegs v bytes insn next)
      (computes : ∀ onFault j saved,
        let s : WpEnv := ⟨h, v.kernel.space, f, onFault, ⟨h.cfg.cpu j, saved⟩⟩
        Ordinary h saved → visible saved.user = a → s.Restarts ⟨saved, v.mem, false⟩ →
        (∀ flags mem, p.At x {a with flags} {v with mem} →
          s.Restarts ⟨{saved with flags},mem,false⟩) →
        Visible.updates s insn {a with rip := next} ⟨saved, v.mem, false⟩ fun b m =>
          p.After x b { v with mem := m }) : Steps x a v
  | call {bytes : List Byte} {next : U64}
      (fetches : Fetches subset h f a.toIntRegs v bytes (.far .syscall) next)
      (stay : ∀ u rcx r11, Plain u → v.kernel.Plain i →
        visible u = { a with toIntRegs := { (a.set .rcx rcx).set .r11 r11 with rip := next } } →
        KernelProgWp f p.scope.linux W goal i ((p.plan i).After x false)
          (syscall .any p.scope i u) [] v) : Steps x a v

end X86.User.Linux
