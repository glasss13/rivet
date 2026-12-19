module
public import Rivet.Machine.Start
public import Rivet.Machine.Flat
@[expose] public section
namespace Rivet
open X86 X86.User X86.User.Linux Internal

def initialState (image : ProcessImage) (boot : Boot) (launch : Launch) (files : FileSystem) :
    MachineState :=
  observe files (visible image.regs) (image.machine boot launch).view

variable {image : ProcessImage} {boot : Boot} {launch : Launch} {file : X86.User.File}

theorem initialState.active (l : image.Valid boot file launch) (page : Nat) :
    (image.state boot launch).mm.lazyFree page = false := by
  change (image.pages.get page).any _ = false
  cases e : image.pages.get page with
  | none => rfl
  | some m =>
    suffices m.state = .normal by simp [this]
    have mapped (i : Image) (segs : image.SegmentsMapped i) (contains : i.contains (page * pageBytes)) :
        m.state = .normal := by
      obtain ⟨low,yes⟩ := Bool.and_eq_true_iff.mp contains
      obtain ⟨g,inside,h⟩ := List.any_eq_true.mp yes
      obtain ⟨frame,found,_⟩ := segs g _ inside h
      rw [Nat.add_sub_of_le ((leb_iff ..).mp low),Nat.mul_div_cancel _ (by decide : 0 < pageBytes),e] at found
      exact congrArg UserPage.state (Option.some.inj found)
    rcases l.only page (by rw [e]; rfl) with fromFile | vdso | stack
    · simp only [ProcessImage.imagePages,Table.get_ofFn,Bool.or_eq_true] at fromFile
      rcases fromFile with h | h
      · exact mapped _ l.segments h
      cases hi : image.interpreter with
      | none => simp [hi] at h
      | some i => exact mapped i (l.linked i hi).segments (by simpa [hi] using h)
    · have v := l.vdso
      cases hv : boot.vdsoFile with
      | none =>
        rw [hv,ProcessImage.HasVdso] at v
        rw [v.2.1] at vdso
        simp [PageRange.contains,nowhere,PageRange.stop,ltb_iff] at vdso
      | some info =>
        rw [hv,ProcessImage.HasVdso] at v
        obtain ⟨base,atBase⟩ := v
        simp only [PageRange.contains,Bool.and_eq_true,leb_iff,ltb_iff,atBase.pages.2] at vdso
        by_cases early : page < base
        · obtain ⟨frame,found⟩ := atBase.data _ vdso.1 early
          rw [e] at found
          exact congrArg UserPage.state (Option.some.inj found)
        have pos : (page - base)*pageBytes < info.image.size := by
          unfold pagesFor pageBytes at *
          omega
        obtain ⟨frame,found⟩ := (atBase.image _ pos).1
        rw [← Nat.add_mul,Nat.add_sub_of_le (by omega),Nat.mul_div_cancel _ (by decide : 0 < pageBytes),e] at found
        exact congrArg UserPage.state (Option.some.inj found)
    · obtain ⟨frame,found⟩ := l.stack _ (Nat.mul_le_mul_right pageBytes stack.1) stack.2
      rw [Nat.mul_div_cancel _ (by decide : 0 < pageBytes),e] at found
      exact congrArg UserPage.state (Option.some.inj found)

theorem initialState.valid {config : UserConfig} {files : FileSystem}
    (features : config.Supports cpuFeatures)
    (l : image.Valid boot file launch) (wf : WellFormed (image.machine boot launch))
    (passes : ∀ call, launch.seccomp.Passes call) :
    Internal.Valid ⟨config,image.pages.space.footprint,files,features⟩
      (visible image.regs) (image.machine boot launch).view := by
  have apart : image.pages.space.Apart := wf.spaceApart rfl
  have null : image.pages.get 0 = none := by
    cases e : image.pages.get 0 with
    | none => rfl
    | some m =>
      have valid := (wf.pages 0 0 m e).1
      contradiction
  have allocated : ∀ k la pa, image.pages.space.lookup k la = some pa →
      pa < (image.frames + image.stackLow) * pageBytes := by
    intro k la pa hit
    obtain ⟨m,page,rfl⟩ := AddressSpace.mapping_of_address hit
    obtain ⟨user,found,rfl⟩ := Option.map_eq_some_iff.mp page
    have bound := l.unused.1 _ _ found
    change user.frame * pageBytes + la % pageBytes < _
    unfold pageBytes
    omega
  refine ⟨?_,⟨rfl,passes,ProcessImage.inherited,initialState.active l,rfl,rfl,null⟩,?_⟩
  case refine_2 => change image.regs.flags.df = false; rw [l.regs.flags]; rfl
  change Layout _ image.pages (image.frames + image.stackLow) image.contents
  constructor
  · intro i j m n left right eq
    exact ((wf.privateApart 0 0 i j m n left right eq).resolve_right (by simp [ProcessImage.machine, ProcessImage.state])).2
  · intro i m found
    have := l.unused.1 i m found
    omega
  · intro pa bound
    refine ⟨l.unused.2 _ (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) bound),trivial,?_⟩
    rintro ⟨⟨la,hit⟩,_⟩
    exact Nat.not_lt_of_le bound (allocated _ la pa hit)
  · intro p ok
    change (pageAccess ((image.pages.get (p.toNat / pageBytes)).map _)).readable = true at ok
    cases e : image.pages.get (p.toNat / pageBytes) with
    | none => simp [e,pageAccess,Access.readable] at ok
    | some m =>
      have := l.low _ (Option.isSome_iff_exists.mpr ⟨m,e⟩)
      unfold taskSize pageBytes
      unfold pageBytes userPages at this
      omega
  intro k p ok
  change access k (pageAccess (image.pages.space.get (p.toNat / pageBytes))) = true at ok
  cases e : image.pages.space.get (p.toNat / pageBytes) with
  | none => rw [e] at ok; cases k <;> contradiction
  | some m =>
    rw [e] at ok
    have allow : m.allows k = true ∧ (k = .execute → m.writable = false) := by
      rcases m with ⟨f,_|_,_|_,_|_,linger⟩ <;> cases k <;>
        simp [pageAccess,Mapping.allows,access,Access.readable,Access.writable,Access.executable] at ok ⊢
    have lookup := AddressSpace.address_allowed e allow.1
    refine ⟨_, lookup, ?_⟩
    cases k with
    | read => trivial
    | write => exact AddressSpace.allows_write lookup
    | execute =>
      exact AddressSpace.allows_execute apart lookup
        (AddressSpace.address_refused e (allow.2 rfl))
    | _ => contradiction

theorem initialState.segment (l : image.Valid boot file launch)
    (files : FileSystem) {g : Elf.Segment} (member : g ∈ image.program.elf.segments)
    (p : BitVec 64) (contains : g.contains p.toNat) (fixed : image.program.base = 0) :
    let s := initialState image boot launch files
    s.kernel.access p = pageAccess (some ⟨0,g.readable,g.writable,g.executable,none⟩) ∧
      s.memory p = (g.byte file p.toNat).toFin := by
  obtain ⟨frame,mapped,held,_⟩ := l.segments g p.toNat member contains
  rw [fixed, Nat.zero_add] at mapped held
  rw [l.parsed.1] at held
  change rights image.pages p = _ ∧ bytesAtAddress image.pages image.contents p = _
  simp only [rights,bytesAtAddress,PageMap.space,Table.get_ofFn,mapped,Option.map_some]
  exact ⟨rfl,congrArg BitVec.toFin held⟩

end Rivet
