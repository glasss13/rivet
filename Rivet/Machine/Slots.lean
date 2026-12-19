-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Adapted to Rivet for ordinary data and stack operands.
module

public import X86Proof.Proofs.Holds
public import X86Proof.Proofs.Insn
public import X86Proof.Proofs.Linear

@[expose] public section
namespace X86.User.WpEnv
open Insn
variable {s : WpEnv} {a : IntRegs} {x : InstrState} {r : Regs} {g src : Gpr}

theorem length_toBytes (v : U64) : v.toBytes.length = 8 := rfl

theorem ofBytes_toBytes (v : U64) : Bits.ofBytes 64 v.toBytes = v :=
  Contents.read_write_place (Table.const 0#8) (loc := List.range 8) rfl List.nodup_range v

/-- Eight aligned bytes are in one page, and are accessed at once. -/
theorem Runs.slot {la : U64} {kind bytes Q} (o : Ordinary s.config r) (plain : Plain x.saved.user)
    (restarts : s.Restarts x) (held : PointsTo s.space s.footprint x.mem kind la.toNat bytes)
    (size : bytes.length = 8) (aligned : la.toNat % 8 = 0) (low : la.toNat < 2 ^ 47)
    (k : ∀ loc, loc = s.space.loc kind la.toNat bytes.length → loc.length = 8 →
      (∀ cpu, Physical.tears cpu .ordinary (loc.headD 0) loc.length = .ret false) → Q loc r x) :
    s.Runs (Sem.locate .ss la 8 kind) r x Q := by
  have span : Span la 8 := ⟨by omega, by omega⟩
  have ⟨a, (found : s.space.lookup kind la.toNat = some a), _⟩ := held.at (k := 0) (by omega)
  refine .bind (.done (o.linearAligned (.flat rfl span) span) ?_)
  refine .bind (.done (o.programAccess _) ?_)
  rw [Physical.locate, show min 8 (pageBytes - la.toNat % pageBytes) = 8 by unfold pageBytes; omega,
    ite_eq_left (by rfl), Physical.locateLines, ite_eq_left (leb_iff.2 (by unfold lineBytes; omega))]
  obtain ⟨m, mapped, rfl⟩ := Option.map_eq_some_iff.1 found
  refine .lift (.bind (.translate plain low found restarts (k _ ?_ rfl fun cpu => ?_)))
  · have next j (within : j < 8) : s.space.lookup kind (la.toNat + j) =
        some (m.frame * pageBytes + la.toNat % pageBytes + j) := by
      have page : (la.toNat + j) / pageBytes = la.toNat / pageBytes := by unfold pageBytes; omega
      rw [AddressSpace.lookup, page, mapped, Option.map_some]
      exact congrArg some (by unfold pageBytes PAddr; omega)
    simp [size, AddressSpace.loc, List.range'_succ, Nat.add_assoc, next, found]
  · have whole : Physical.within 8 (m.frame * pageBytes + la.toNat % pageBytes) 8 = true :=
      leb_iff.2 (by unfold pageBytes; omega)
    simp [Physical.tears, Physical.tearing, List.range'_succ, whole]
    rfl

theorem permits_loc {space : AddressSpace} {kind la size} :
    space.Permits kind (space.loc kind la size) :=
  fun _ inside => (AddressSpace.mem_loc inside).elim fun _ found => ⟨_, found.2⟩

theorem stackOffset {env d} (o : Ordinary s.config r) :
    Sem.stackOffset d env r = .ret (r.gpr.get .rsp + d, r) := by
  refine bind_done rfl ?_
  rw [show Sem.stackBits r = 64 by simp [Sem.stackBits, o.long]]
  simp [pure, Bits.zext, Bits.slice]

theorem moveStack {env d} (o : Ordinary s.config r) : Sem.moveStack d env r =
    .ret ((), { r with gpr := r.gpr.set .rsp (r.gpr.get .rsp + d) }) := by
  refine bind_done rfl (bind_done rfl ?_)
  rw [show Sem.stackBits r = 64 by simp [Sem.stackBits, o.long]]
  simp [Bits.splice, Bits.zext, Bits.slice, ← BitVec.xor_assoc]
  rfl

variable {sp v : U64} (plain : Plain x.saved.user) (restarts : s.Restarts x)
  (aligned : sp.toNat % 8 = 0) (low : sp.toNat < 2 ^ 47)
include plain restarts aligned low

theorem Runs.storeSlot {old Q} (o : Ordinary s.config r)
    (held : PointsTo s.space s.footprint x.mem .write sp.toNat old) (size : old.length = 8)
    (k : Q () r { x with mem := s.space.store x.mem sp.toNat v.toBytes }) :
    s.Runs (Sem.locate .ss sp 8 .write) r x fun loc r y => s.Runs (Sem.store loc v) r y Q := by
  refine .slot o plain restarts held size aligned low fun loc here eight whole => ?_
  refine .bind (.done rfl (.lift ?_))
  have zip : loc.place v = loc.zip v.toBytes := by
    apply List.ext_getElem <;> simp [Loc.place, Bits.toBytes, eight]
  have places : (loc.place v).loc = _ := (loc.place_loc v).trans here
  rw [AddressSpace.store, length_toBytes, ← size, ← here, ← zip] at k
  simp only [Physical.store, Physical.split, whole]
  exact ⟨(places ▸ permits_loc :), (places ▸ held.writes :), k⟩

theorem Runs.loadSlot {Q} (o : Ordinary s.config r)
    (held : PointsTo s.space s.footprint x.mem .read sp.toNat v.toBytes) (k : Q v r x) :
    s.Runs (Sem.locate .ss sp 8 .read) r x fun loc r y => s.Runs (Sem.load 64 loc) r y Q := by
  refine .slot o plain restarts held rfl aligned low fun loc here eight whole => ?_
  refine .bind (.done rfl (.lift ?_))
  simp only [Physical.load, Physical.split, whole]
  refine ⟨trivial, .inl ⟨here ▸ permits_loc, fun seen same => ?_⟩⟩
  have value : v = 0#64 ||| Bits.zext 64 (seen.read (8 * loc.length) loc) <<< 0 := by
    rw [Contents.read, eight, here, held.seen same, ofBytes_toBytes]
    simp [Bits.zext]
  rwa [value] at k

theorem Computes.push {old Q} (rsp : a.gpr.get .rsp = sp + 8#64)
    (held : PointsTo s.space s.footprint x.mem .write sp.toNat old) (size : old.length = 8)
    (k : Q (a.set .rsp sp) (s.space.store x.mem sp.toNat (a.gpr.get g).toBytes)) :
    s.Computes (.stack (.push .b64 (.reg (.low g)))) a x Q := by
  rintro r o rfl
  refine .bind (.done rfl ?_)
  obtain rfl : r.gpr.get .rsp + -8#64 = sp := by
    rw [show r.gpr.get .rsp = _ from rsp, ← BitVec.sub_eq_add_neg, BitVec.add_sub_cancel]
  refine .bind (.done rfl (.bind (.bind (.done (stackOffset o) ?_))))
  refine .mono (.storeSlot plain restarts aligned low o held size ?_) fun _ _ _ => .bind
  exact .done (moveStack o) ⟨rfl, _, rfl, k⟩

theorem Computes.pop {Q} (rsp : a.gpr.get .rsp = sp)
    (held : PointsTo s.space s.footprint x.mem .read sp.toNat v.toBytes)
    (k : Q ((a.set .rsp (sp + 8#64)).set g v) x.mem) :
    s.Computes (.stack (.pop .b64 (.reg (.low g)))) a x Q := by
  rintro r o rfl
  refine .bind (.done rfl ?_)
  subst rsp
  refine .bind (.bind (.done (stackOffset o) (.bind ?_)))
  rw [BitVec.add_zero]
  refine .mono (.loadSlot plain restarts aligned low o held ?_) fun _ _ _ => .bind
  exact .bind (.done (moveStack o) ⟨rfl, _, rfl, k⟩)

end X86.User.WpEnv

namespace X86.User.WpEnv
open Insn
variable {s : WpEnv} {a : IntRegs} {x : InstrState} {r : Regs}

theorem Runs.dataSlot {la : U64} {kind bytes Q} (o : Ordinary s.config r) (plain : Plain x.saved.user)
    (restarts : s.Restarts x) (held : PointsTo s.space s.footprint x.mem kind la.toNat bytes)
    (size : bytes.length = 8) (aligned : la.toNat % 8 = 0) (low : la.toNat < 2 ^ 47)
    (k : ∀ loc, loc = s.space.loc kind la.toNat bytes.length → loc.length = 8 →
      (∀ cpu, Physical.tears cpu .ordinary (loc.headD 0) loc.length = .ret false) → Q loc r x) :
    s.Runs (Sem.locate .ds la 8 kind) r x Q := by
  have span : Span la 8 := ⟨by omega, by omega⟩
  have ⟨a, (found : s.space.lookup kind la.toNat = some a), _⟩ := held.at (k := 0) (by omega)
  refine .bind (.done (o.linearAligned (.flat rfl span) span) ?_)
  refine .bind (.done (o.programAccess _) ?_)
  rw [Physical.locate, show min 8 (pageBytes - la.toNat % pageBytes) = 8 by unfold pageBytes; omega,
    ite_eq_left (by rfl), Physical.locateLines, ite_eq_left (leb_iff.2 (by unfold lineBytes; omega))]
  obtain ⟨m, mapped, rfl⟩ := Option.map_eq_some_iff.1 found
  refine .lift (.bind (.translate plain low found restarts (k _ ?_ rfl fun cpu => ?_)))
  · have next j (within : j < 8) : s.space.lookup kind (la.toNat + j) =
        some (m.frame * pageBytes + la.toNat % pageBytes + j) := by
      have page : (la.toNat + j) / pageBytes = la.toNat / pageBytes := by unfold pageBytes; omega
      rw [AddressSpace.lookup, page, mapped, Option.map_some]
      exact congrArg some (by unfold pageBytes PAddr; omega)
    simp [size, AddressSpace.loc, List.range'_succ, Nat.add_assoc, next, found]
  · have whole : Physical.within 8 (m.frame * pageBytes + la.toNat % pageBytes) 8 = true :=
      leb_iff.2 (by unfold pageBytes; omega)
    simp [Physical.tears, Physical.tearing, List.range'_succ, whole]
    rfl

variable {sp v : U64} (plain : Plain x.saved.user) (restarts : s.Restarts x)
  (aligned : sp.toNat % 8 = 0) (low : sp.toNat < 2 ^ 47)
include plain restarts aligned low

theorem Runs.storeData {old Q} (o : Ordinary s.config r)
    (held : PointsTo s.space s.footprint x.mem .write sp.toNat old) (size : old.length = 8)
    (k : Q () r { x with mem := s.space.store x.mem sp.toNat v.toBytes }) :
    s.Runs (Sem.locate .ds sp 8 .write) r x fun loc r y => s.Runs (Sem.store loc v) r y Q := by
  refine .dataSlot o plain restarts held size aligned low fun loc here eight whole => ?_
  refine .bind (.done rfl (.lift ?_))
  have zip : loc.place v = loc.zip v.toBytes := by
    apply List.ext_getElem <;> simp [Loc.place, Bits.toBytes, eight]
  have places : (loc.place v).loc = _ := (loc.place_loc v).trans here
  rw [AddressSpace.store, length_toBytes, ← size, ← here, ← zip] at k
  simp only [Physical.store, Physical.split, whole]
  exact ⟨(places ▸ permits_loc :), (places ▸ held.writes :), k⟩

theorem Runs.loadData {Q} (o : Ordinary s.config r)
    (held : PointsTo s.space s.footprint x.mem .read sp.toNat v.toBytes) (k : Q v r x) :
    s.Runs (Sem.locate .ds sp 8 .read) r x fun loc r y => s.Runs (Sem.load 64 loc) r y Q := by
  refine .dataSlot o plain restarts held rfl aligned low fun loc here eight whole => ?_
  refine .bind (.done rfl (.lift ?_))
  simp only [Physical.load, Physical.split, whole]
  refine ⟨trivial, .inl ⟨here ▸ permits_loc, fun seen same => ?_⟩⟩
  have value : v = 0#64 ||| Bits.zext 64 (seen.read (8 * loc.length) loc) <<< 0 := by
    rw [Contents.read, eight, here, held.seen same, ofBytes_toBytes]
    simp [Bits.zext]
  rwa [value] at k

end X86.User.WpEnv

namespace X86.User.WpEnv
open Insn
variable {s : WpEnv} {a : IntRegs} {x : InstrState} {r : Regs}

def addr (base : Gpr) (disp : U64) : Address := ⟨.ds, .regs (some base) none, disp, .b64⟩
def st (base : Gpr) (disp : U64) (src : Gpr) : Instr :=
  .move (.mov .b64 (.mem (addr base disp) (.reg (.low src))))
def ld (base : Gpr) (disp : U64) (dst : Gpr) : Instr :=
  .move (.mov .b64 (.reg (.low dst) (.mem (addr base disp))))

variable {base src dst : Gpr} {d sp v : U64}

theorem offset64 {env} : effectiveAddress (addr base d) env r =
    .ret (r.gpr.get base + d, r) := by
  simp [effectiveAddress, addr, AddrOrigin.value, Bits.zext, pure]
  rfl

variable (plain : Plain x.saved.user) (restarts : s.Restarts x)
  (aligned : sp.toNat % 8 = 0) (low : sp.toNat < 2 ^ 47)
include plain restarts aligned low

theorem Computes.st {old Q} (ptr : a.gpr.get base + d = sp)
    (held : PointsTo s.space s.footprint x.mem .write sp.toNat old) (size : old.length = 8)
    (k : Q a (s.space.store x.mem sp.toNat (a.gpr.get src).toBytes)) :
    s.Computes (st base d src) a x Q := by
  rintro r o rfl
  subst sp
  refine .bind (.done rfl (.bind (.done rfl (.bind (.bind (.done offset64 ?_))))))
  exact .storeData plain restarts aligned low o held size ⟨rfl, _, rfl, k⟩

theorem Computes.ld {Q} (ptr : a.gpr.get base + d = sp)
    (held : PointsTo s.space s.footprint x.mem .read sp.toNat v.toBytes)
    (k : Q (a.set dst v) x.mem) : s.Computes (ld base d dst) a x Q := by
  rintro r o rfl
  subst sp
  refine .bind (.done rfl (.bind (.bind (.bind (.done offset64 ?_)))))
  refine .loadData plain restarts aligned low o held ?_
  exact ⟨rfl, _, rfl, k⟩

end X86.User.WpEnv

namespace X86.User.WpEnv
open Insn
variable {s : WpEnv} {a : IntRegs} {x : InstrState} {r : Regs}

def ssAddr (base : Gpr) (disp : U64) : Address := ⟨.ss, .regs (some base) none, disp, .b64⟩
def stSS (base : Gpr) (disp : U64) (src : Gpr) : Instr :=
  .move (.mov .b64 (.mem (ssAddr base disp) (.reg (.low src))))
def ldSS (base : Gpr) (disp : U64) (dst : Gpr) : Instr :=
  .move (.mov .b64 (.reg (.low dst) (.mem (ssAddr base disp))))

variable {base src dst : Gpr} {d sp v : U64}

theorem offsetSS {env} : effectiveAddress (ssAddr base d) env r =
    .ret (r.gpr.get base + d, r) := by
  simp [effectiveAddress, ssAddr, AddrOrigin.value, Bits.zext, pure]
  rfl

variable (plain : Plain x.saved.user) (restarts : s.Restarts x)
  (aligned : sp.toNat % 8 = 0) (low : sp.toNat < 2 ^ 47)
include plain restarts aligned low

theorem Computes.stSS {old Q} (ptr : a.gpr.get base + d = sp)
    (held : PointsTo s.space s.footprint x.mem .write sp.toNat old) (size : old.length = 8)
    (k : Q a (s.space.store x.mem sp.toNat (a.gpr.get src).toBytes)) :
    s.Computes (stSS base d src) a x Q := by
  rintro r o rfl
  subst sp
  refine .bind (.done rfl (.bind (.done rfl (.bind (.bind (.done offsetSS ?_))))))
  exact .storeSlot plain restarts aligned low o held size ⟨rfl, _, rfl, k⟩

theorem Computes.ldSS {Q} (ptr : a.gpr.get base + d = sp)
    (held : PointsTo s.space s.footprint x.mem .read sp.toNat v.toBytes)
    (k : Q (a.set dst v) x.mem) : s.Computes (ldSS base d dst) a x Q := by
  rintro r o rfl
  subst sp
  refine .bind (.done rfl (.bind (.bind (.bind (.done offsetSS ?_)))))
  refine .loadSlot plain restarts aligned low o held ?_
  exact ⟨rfl, _, rfl, k⟩

end X86.User.WpEnv
