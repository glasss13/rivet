module
import Rivet
open Rivet

-- The same placement supports both store laws. Identifying the whole parent requires its length.
example (r q : Region) (p : BitVec 64) (n : Nat) (h : r.Has p n) (full : r.length = n)
    (sep : q.Apart r) (m src : Memory) :
    (r.at p n h).Same src (m.storeBytes p n src) ∧ q.Same m (m.storeBytes p n src) := by
  rw [h.at_eq_self full]
  exact ⟨Region.Same.storeBytes_inside h (Nat.le_of_eq full) m src,
    Region.Same.storeBytes_apart h sep m src⟩

-- The exact write and an untouched neighbor can both lie in the same larger buffer.
example (r : Region) (p : BitVec 64) (room : r.Has p 32) (m src : Memory) :
    readSlice (m.storeBytes p 16 src) (p + 8#64) 8 = readSlice src (p + 8#64) 8 ∧
    readBytes (m.storeBytes p 16 src) (p + 16#64) 8 = readBytes m (p + 16#64) 8 := by
  fail_if_success have : r.Same src (m.storeBytes p 16 src) := by rivet_known
  fail_if_success
    have : readBytes (m.storeBytes p 16 src) (p + 12#64) 8 = readBytes src (p + 12#64) 8 := by rivet_known
  rivet_known

-- The write touches exactly the listed slice even if its placement names a larger parent.
private def store : Code := Code.ofBytes 0x1000 [0x48, 0x89, 0x07]
example (s : MachineState) (pc : s.status = .running 0x1000) (loaded : s.Holds store)
    (r : Region) (h : r.Has (s.registers .rdi) 8) (w : s.kernel.Writes r) :
    Block s {memory := [r.at (s.registers .rdi) 8 h]} (fun t => t.status = .running 0x1003) := by
  rivet_step
  exact Block.done

-- Changing access to one slot preserves the permissions on its neighbor.
example (r : Region) (p : BitVec 64) (k : Kernel) (h : r.Has p 8) (next : r.Has (p + 8#64) 8)
    (w : k.Writes r) : (k.setAccess p 8 .protNone).Writes (r.at (p + 8#64) 8 next) := by
  rivet_known

-- clock_gettime followed by a load of the nanoseconds field.
private def clockLoad : Code := Code.ofBytes 0x1000 [0x0f, 0x05, 0x48, 0x8b, 0x46, 0x08]
example (s : MachineState) (pc : s.status = .running 0x1000) (loaded : s.Holds clockLoad)
    (number : s.registers .rax = 228#64) (id : s.registers .rdi = 1#64)
    (buf : Region) (has : buf.Has (s.registers .rsi) 16) (w : s.kernel.Writes buf) :
    Block s {registers := [.rax, .rcx, .r11], memory := [buf]}
      (fun t => t.status = .running 0x1006 ∧ (t.registers .rax).toNat < 1000000000) := by
  rivet_step to 0x1006
  exact Block.done
