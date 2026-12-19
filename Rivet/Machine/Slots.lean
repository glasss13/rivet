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

theorem length_toBytes (v : U64) : v.toBytes.length = 8 := rfl

theorem ofBytes_toBytes (v : U64) : Bits.ofBytes 64 v.toBytes = v :=
  Contents.read_write_place (Table.const 0#8) (loc := List.range 8) rfl List.nodup_range v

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

theorem Runs.slot {seg : Seg} {off la : U64} {kind bytes Q} (o : Ordinary s.config r)
    (plain : Plain x.saved.user) (restarts : s.Restarts x)
    (held : PointsTo s.space s.footprint x.mem kind la.toNat bytes)
    (size : bytes.length = 8) (low : la.toNat + 8 ≤ 2 ^ 47)
    (names : Span la 8 → Names r seg off 8 la)
    (k : Q (s.space.loc kind la.toNat bytes.length) r x) :
    s.Runs (Sem.locate seg off 8 kind) r x Q := by
  have span : Span la 8 := ⟨low, by decide⟩
  refine .bind (.done (o.linearAligned (names span) span) ?_)
  refine .bind (.done (o.programAccess _) ?_)
  rw [size] at k
  exact .lift (.locateWord plain restarts held size low k)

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
include plain restarts low

theorem Runs.storeSlot {seg : Seg} {off : U64} {old Q} (apart : s.space.Apart) (o : Ordinary s.config r)
    (held : PointsTo s.space s.footprint x.mem .write sp.toNat old) (size : old.length = 8)
    (names : Span sp 8 → Names r seg off 8 sp)
    (k : Q () r { x with mem := s.space.store x.mem sp.toNat v.toBytes }) :
    s.Runs (Sem.locate seg off 8 .write) r x fun loc r y => s.Runs (Sem.store loc v) r y Q := by
  refine .slot o plain restarts held size low names ?_
  let loc := s.space.loc .write sp.toNat old.length
  have eight : loc.length = 8 := (List.length_map (f := x.mem.get) (as := loc)).symm.trans ((congrArg List.length held.values).trans size)
  refine .bind (.done rfl (.lift ?_))
  have zip : loc.place v = loc.zip v.toBytes := by
    apply List.ext_getElem <;> simp [Loc.place, Bits.toBytes, eight]
  rw [AddressSpace.store, length_toBytes, ← size, ← zip] at k
  exact .writeAll (by decide) (uniqueLoc apart) permits_loc held.writes k

theorem Runs.loadSlot {seg : Seg} {off : U64} {Q} (o : Ordinary s.config r)
    (held : PointsTo s.space s.footprint x.mem .read sp.toNat v.toBytes)
    (names : Span sp 8 → Names r seg off 8 sp) (k : Q v r x) :
    s.Runs (Sem.locate seg off 8 .read) r x fun loc r y => s.Runs (Sem.load 64 loc) r y Q := by
  refine .slot o plain restarts held rfl low names ?_
  refine .bind (.done rfl (.lift (.readAll permits_loc (fun _ h => held.allows h) ?_)))
  rw [Contents.read,held.values,ofBytes_toBytes]
  exact k

theorem Computes.pop {Q} (rsp : a.gpr.get .rsp = sp)
    (held : PointsTo s.space s.footprint x.mem .read sp.toNat v.toBytes)
    (k : Q ((a.set .rsp (sp + 8#64)).set g v) x.mem) :
    s.Computes (.stack (.pop .b64 (.reg (.low g)))) a x Q := by
  rintro r o rfl
  refine .bind (.done rfl ?_)
  subst rsp
  refine .bind (.bind (.done (stackOffset o) (.bind ?_)))
  rw [BitVec.add_zero]
  refine .mono (.loadSlot plain restarts low o held (Names.flat rfl) ?_) fun _ _ _ => .bind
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
include plain restarts low flat ptr

theorem Computes.st {old Q} (apart : s.space.Apart) (held : PointsTo s.space s.footprint x.mem .write sp.toNat old)
    (size : old.length = 8) (k : Q a (s.space.store x.mem sp.toNat (a.gpr.get src).toBytes)) :
    s.Computes (.move (.mov .b64 (.mem addr (.reg (.low src))))) a x Q := by
  rintro r o rfl
  refine .bind (.done rfl (.bind (.done rfl (.bind (.bind (.done (ptr r rfl) ?_))))))
  exact .storeSlot plain restarts low apart o held size (Names.flat (flat r)) ⟨rfl, _, rfl, k⟩

theorem Computes.ld {Q} (held : PointsTo s.space s.footprint x.mem .read sp.toNat v.toBytes)
    (k : Q (a.set dst v) x.mem) :
    s.Computes (.move (.mov .b64 (.reg (.low dst) (.mem addr)))) a x Q := by
  rintro r o rfl
  refine .bind (.done rfl (.bind (.bind (.bind (.done (ptr r rfl) ?_)))))
  refine .loadSlot plain restarts low o held (Names.flat (flat r)) ?_
  exact ⟨rfl, _, rfl, k⟩

end X86.User.WpEnv
