-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Adapted to Rivet for ordinary data and stack operands.
module

public import X86Proof.Proofs.Holds
public import X86Proof.Proofs.Insn
public import Rivet.Machine.Translate

@[expose] public section
namespace X86.User.WpEnv
open Insn
variable {s : WpEnv} {a : IntRegs} {x : InstrState} {r : Regs} {g src : Gpr}

theorem length_toBytes {n} (v : Bits n) : v.toBytes.length = n / 8 := by simp [Bits.toBytes]

theorem ofBytes_toBytes {n} (v : Bits (8 * n)) : Bits.ofBytes (8 * n) v.toBytes = v := by
  rw [Bits.toBytes, show 8 * n / 8 = n by omega]
  let t : Contents := Table.ofFn (v.lane 8)
  change t.read (8 * n) (List.range n) = v
  rw [eq_comm, ← Contents.holds_place (by simp), Contents.holds_iff, Loc.place, List.forall_mem_map]
  rintro ⟨i,j⟩ hit
  obtain ⟨h,rfl⟩ := List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp hit)
  simp [t]

theorem uniqueLoc {space : AddressSpace} {kind la size} (apart : space.Apart) :
    (space.loc kind la size).Nodup := by
  induction size generalizing la with
  | zero => exact .nil
  | succ n ih =>
    rw [AddressSpace.loc, List.range'_succ,List.filterMap_cons]
    cases e : space.lookup kind la with
    | none => exact ih (la := la + 1)
    | some a =>
      refine List.nodup_cons.mpr ⟨?_,ih (la := la + 1)⟩
      intro inside
      obtain ⟨j,_,found⟩ := AddressSpace.mem_loc (la := la+1) (size := n) (kind := kind)
        (space := space) inside
      have := apart _ _ _ _ _ e found
      omega

theorem Runs.slot {seg : Seg} {off la : U64} {kind bytes Q n} (bound : 0 < n ∧ n ≤ 8) (o : Ordinary s.config r)
    (plain : Plain x.saved.user) (restarts : s.Restarts x)
    (held : PointsTo s.space s.footprint x.mem kind la.toNat bytes)
    (size : bytes.length = n) (low : la.toNat + n ≤ 2 ^ 47)
    (names : Span la n → Names r seg off n la)
    (k : Q (s.space.loc kind la.toNat bytes.length) r x) :
    s.Runs (Sem.locate seg off n kind) r x Q := by
  have span : Span la n := ⟨low, bound.1⟩
  refine .bind (.done (o.linearAligned (names span) span) ?_)
  refine .bind (.done (o.programAccess _) ?_)
  rw [size] at k
  exact .lift (.locateWord bound plain restarts held size low k)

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
  (low : sp.toNat + 8 ≤ 2 ^ 47)
include plain restarts

theorem Runs.storeSlot {n : Nat} {v : Bits n} (bound : 8 ≤ n ∧ n ≤ 64)
    (low : sp.toNat + n / 8 ≤ 2 ^ 47) {seg : Seg} {off : U64} {old Q} (apart : s.space.Apart) (o : Ordinary s.config r)
    (held : PointsTo s.space s.footprint x.mem .write sp.toNat old) (size : old.length = (n / 8))
    (names : Span sp (n / 8) → Names r seg off (n / 8) sp)
    (k : Q () r { x with mem := s.space.store x.mem sp.toNat v.toBytes }) :
    s.Runs (Sem.locate seg off (n / 8) .write) r x fun loc r y => s.Runs (Sem.store loc v) r y Q := by
  refine .slot ⟨by omega,by omega⟩ o plain restarts held size low names ?_
  let loc := s.space.loc .write sp.toNat old.length
  have length : loc.length = (n / 8) := (List.length_map (f := x.mem.get) (as := loc)).symm.trans ((congrArg List.length held.values).trans size)
  refine .bind (.done rfl (.lift ?_))
  have zip : loc.place v = loc.zip v.toBytes := by
    apply List.ext_getElem <;> simp [Loc.place, Bits.toBytes, length]
  rw [AddressSpace.store, length_toBytes, ← size, ← zip] at k
  exact .writeAll bound.2 (uniqueLoc apart) permits_loc held.writes k

theorem Runs.loadSlot {n : Nat} {v : Bits (8 * n)} (bound : 0 < n ∧ n ≤ 8)
    (low : sp.toNat + n ≤ 2 ^ 47) {seg : Seg} {off : U64} {Q} (o : Ordinary s.config r)
    (held : PointsTo s.space s.footprint x.mem .read sp.toNat v.toBytes)
    (names : Span sp n → Names r seg off n sp) (k : Q v r x) :
    s.Runs (Sem.locate seg off n .read) r x fun loc r y => s.Runs (Sem.load (8 * n) loc) r y Q := by
  refine .slot bound o plain restarts held (by rw [length_toBytes]; omega) low names ?_
  refine .bind (.done rfl (.lift (.readAll permits_loc (fun _ h => held.allows h) ?_)))
  rw [Contents.read,held.values,ofBytes_toBytes]
  exact k

include low

theorem Computes.pop {Q} (rsp : a.gpr.get .rsp = sp)
    (held : PointsTo s.space s.footprint x.mem .read sp.toNat v.toBytes)
    (k : Q ((a.set .rsp (sp + 8#64)).set g v) x.mem) :
    s.Computes (.stack (.pop .b64 (.reg (.low g)))) a x Q := by
  rintro r o rfl
  refine .bind (.done rfl ?_)
  subst rsp
  refine .bind (.bind (.done (stackOffset o) (.bind ?_)))
  rw [BitVec.add_zero]
  refine .mono (.loadSlot (n := 8) plain restarts (by decide) low o held (Names.flat rfl) ?_) fun _ _ _ => .bind
  exact .bind (.done (moveStack o) ⟨rfl, _, rfl, k⟩)

end X86.User.WpEnv

namespace X86.User.WpEnv
open Insn
variable {s : WpEnv} {a : IntRegs} {x : InstrState} {r : Regs} {src dst : Gpr}
  {addr : Address} {sp v : U64}
  (plain : Plain x.saved.user) (restarts : s.Restarts x)
  (low : sp.toNat + 8 ≤ 2 ^ 47)
  (flat : ∀ r, Segmentation.longModeBase r addr.seg = 0#64)
  (ptr : ∀ r : Regs, intRegs r.user = a → effectiveAddress addr s.env r = .ret (sp,r))
include plain restarts flat ptr

theorem Computes.st (w : Size) (low : sp.toNat + w.bytes ≤ 2 ^ 47)
    {old Q} (apart : s.space.Apart) (held : PointsTo s.space s.footprint x.mem .write sp.toNat old)
    (size : old.length = w.bytes) (k : Q a (s.space.store x.mem sp.toNat (Bits.zext w.bits (a.gpr.get src)).toBytes)) :
    s.Computes (.move (.mov w (.mem addr (.reg (.low src))))) a x Q := by
  rintro r o rfl
  cases w <;> refine .bind (.done rfl (.bind (.done rfl (.bind (.bind (.done (ptr r rfl) ?_))))))
  all_goals exact .storeSlot plain restarts (by decide) low apart o held size (Names.flat (flat r)) ⟨rfl, _, rfl, k⟩

theorem Computes.ld (w : Size32Up) {v : Bits (8 * w.bytes)} (low : sp.toNat + w.bytes ≤ 2 ^ 47)
    {Q} (held : PointsTo s.space s.footprint x.mem .read sp.toNat v.toBytes)
    (k : Q (a.set dst (v.setWidth 64)) x.mem) :
    s.Computes (.move (.mov w.size (.reg (.low dst) (.mem addr)))) a x Q := by
  rintro r o rfl
  cases w <;> refine .bind (.done rfl (.bind (.bind (.bind (.done (ptr r rfl) ?_)))))
  all_goals refine .loadSlot plain restarts (by decide) low o held (Names.flat (flat r)) ?_
  all_goals exact ⟨rfl, _, rfl, k⟩

end X86.User.WpEnv
