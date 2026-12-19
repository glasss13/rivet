module
public import Rivet.Machine.Slots
@[expose] public section
namespace X86.User.WpEnv
open Insn
variable {s : WpEnv} {a : IntRegs} {x : InstrState} {Q : IntRegs → Contents → Prop}
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem noShadow {r : Regs} (o : Ordinary s.config r) : r.shadowActive = false := by
  have user : r.inUserMode = true := by rw [Regs.inUserMode, o.system.ring3]; rfl
  rw [Regs.shadowActive,Regs.shadowEnabled,Regs.cetControl,ite_eq_left user,o.system.noCet]
  change (_ && false && _) = false
  simp

theorem Computes.jump {d : U64} (low : (a.rip + d).toNat < 2^47)
    (k : Q {a with rip := a.rip + d} x.mem) :
    s.Computes (.branch (.jmp .b64 d)) a x Q := by
  rintro r o rfl
  refine .bind (.done rfl (.bind (.done rfl ?_)))
  exact .jump (target := r.rip + d) o low ⟨rfl,_,rfl,k⟩

variable {sp v : U64} (plain : Plain x.saved.user) (restarts : s.Restarts x)
  (low : sp.toNat + 8 ≤ 2 ^ 47)
include plain restarts low

theorem Computes.ret (rsp : a.gpr.get .rsp = sp)
    (held : PointsTo s.space s.footprint x.mem .read sp.toNat v.toBytes)
    (target : v.toNat < 2^47)
    (k : Q {a.set .rsp (sp + 8#64) with rip := v} x.mem) :
    s.Computes (.branch (.ret .b64 0#16)) a x Q := by
  rintro r o rfl
  subst sp
  refine .bind (.done rfl (.bind (.bind (.done rfl ?_))))
  rw [noShadow o]
  refine .bind (.done (stackOffset o) ?_)
  rw [BitVec.add_zero]
  refine .bind ?_
  refine .mono (.loadSlot (n := 8) plain restarts (by decide) low o held (Names.flat rfl) ?_) fun _ _ _ => .bind
  refine .bind (.done (moveStack o) ?_)
  let t := {r with gpr := r.gpr.set .rsp (r.gpr.get .rsp + 8#64)}
  have ot : Ordinary s.config t := ⟨{o.user with},o.system,o.hidden⟩
  refine .done rfl (.bind (.jump ot target ?_))
  refine .done (moveStack (ot.setRip v)) ?_
  have zero (g : Table Gpr U64) : g.set .rsp (g.get .rsp + Bits.zext 64 0#16) = g := by
    apply Table.ext
    intro j
    simp [Table.get_set,Bits.zext]
    intro eq; rw [eq]
  rw [zero]
  exact ⟨rfl,_,rfl,k⟩

theorem Runs.callTo {r : Regs} {old} {Q : Unit → Regs → InstrState → Prop}
    {addr : U64} {shadow : Bool} (apart : s.space.Apart) (o : Ordinary s.config r)
    (rsp : r.gpr.get .rsp = sp + 8#64)
    (held : PointsTo s.space s.footprint x.mem .write sp.toNat old) (size : old.length = 8)
    (target : addr.toNat < 2^47)
    (k : Q () {r with gpr := r.gpr.set .rsp sp, rip := addr}
      {x with mem := s.space.store x.mem sp.toNat r.rip.toBytes}) :
    s.Runs (Insn.callTo .b64 addr shadow) r x Q := by
  obtain rfl : r.gpr.get .rsp + -8#64 = sp := by
    rw [show r.gpr.get .rsp = _ from rsp, ← BitVec.sub_eq_add_neg, BitVec.add_sub_cancel]
  refine .bind (.bind (.done rfl ?_))
  rw [noShadow o, Bool.and_false]
  refine .bind (.bind (.lift ?_))
  refine ⟨trivial, fun free _ => ?_⟩
  have check : Sem.checkTarget addr s.env r = .ret ((),r) :=
    bind_done (o.linearCode (canonical_low target)) rfl
  have early (m : Sem Unit) : Sem.beforeFault (Sem.checkTarget addr) m s.env r = .ret ((),r) := by
    refine bind_done (attempt_done (a := ((),r)) ?_) rfl
    exact bind_done check rfl
  simp only [User.Wp]
  refine .done (when_done (early _)) ?_
  refine .bind (.bind (.done (stackOffset o) ?_))
  refine .mono (.storeSlot plain restarts (by decide) low apart o held size (Names.flat rfl) ?_) fun _ _ _ => .bind
  refine .done (moveStack o) ?_
  let t := {r with gpr := r.gpr.set .rsp (r.gpr.get .rsp + -8#64)}
  have ot : Ordinary s.config t := ⟨{o.user with},o.system,o.hidden⟩
  refine .bind (.bind (.done rfl (.done (when_false ?_) ?_)))
  · change (t.shadowActive && !t.in64BitMode) = false
    rw [noShadow ot,Bool.false_and]
  exact .jump (target := addr) ot target k
theorem Computes.call {d : U64} {old} (apart : s.space.Apart) (rsp : a.gpr.get .rsp = sp + 8#64)
    (held : PointsTo s.space s.footprint x.mem .write sp.toNat old) (size : old.length = 8)
    (target : (a.rip + d).toNat < 2^47)
    (k : Q {a.set .rsp sp with rip := a.rip + d} (s.space.store x.mem sp.toNat a.rip.toBytes)) :
    s.Computes (.branch (.call .b64 d)) a x Q := by
  rintro r o rfl
  refine .bind (.done rfl (.bind (.done rfl ?_)))
  exact .callTo plain restarts low apart o rsp held size target ⟨rfl,_,rfl,k⟩

omit plain restarts low in
theorem trackingOff {r : Regs} (o : Ordinary s.config r) : r.tracking = false := by
  rw [Regs.tracking,o.enforcement]
  change (_ && false && _) = false
  simp

omit plain restarts low in
theorem tracking {r : Regs} (o : Ordinary s.config r) (t : Tracking) :
    t.apply s.env r = .ret ((),r) := by
  exact bind_done rfl (when_done (bind_done rfl (when_done (bind_done rfl (when_false (trackingOff o))))))

end X86.User.WpEnv
