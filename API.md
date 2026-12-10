# Rivet API

Public names live in `Rivet`; instruction specs live in `Rivet.Contract`. Never reference `Rivet.Internal`.

Start every proof file with:

```lean
module
public import Rivet
@[expose] public section
open Rivet
```

`module` stops Lean from unfolding model internals (preventing slowness and recursion-limit hits). `public import` and `@[expose] public section` make theorems visible to importing files.

## Blocks & Loops

- `Block s c Q` (4th arg `t := s` is the current state while stepping): for all undefined flag values and returning system call results under the model's environment assumptions, execution from `s` reaches a state `t` with `Q t` and `t.Except s c`.
- `s.Holds code`: every byte of `code` is a byte of `s.code`, the executable bytes of `s`. State it at the block's start, `(loaded : s.Holds code)`.
- `Changes`: `{ registers := [...], xmm := [...], memory := [...], kernel := true, files := true }` (`registers : List Reg`, `xmm : List Xmm`, all default `[]`; `kernel`, `files : Bool`, default `false`). `.all` permits every change. Multi-line fields must start in the same column, or Lean reports `expected '}'`.
- `t.Except s c`: for a restricted change, every register not in `c.registers`, every `xmmRegisters` entry not in `c.xmm`, and every memory read disjoint from `c.memory` equals `s`; `t.kernel = s.kernel` unless `c.kernel`; and `sameFiles : t.files = s.files` unless `c.files`. For every `c`, even `.all`, `sameCode : t.code = s.code`: no instruction changes the code. Does not cover flags or `status` (state those in `Q`). Saved-and-restored registers do not need to be listed.

Closing and composing blocks:

- `exact Block.done` — ends the block, proving `Q` and `t.Except s c` via `rivet_known` (tries both sides of `∨` in `Q`).
- `exact Block.done proofOfQ` — supply `Q` explicitly (e.g. `⟨by rivet_known, by rivet_arith [bound]⟩`); `t.Except s c` is still proved automatically.
- `Block.then` — run a block term (such as a loop) and continue from its end state:
  `refine Block.then (c₁ := c) (P := P) (Block.loop …) fun u kept post => ?_`
- `Block.loop` — prove a loop starting at `t`:

```lean
Block.loop (invariant : MachineState → Prop) (measure : MachineState → Nat) (holds : invariant t)
  (body : ∀ cur, cur.Except t c → invariant cur →
    Block t c (fun next => invariant next ∧ measure next < measure cur ∨ exit next) cur) :
  Block t c exit
```

Example:

```lean
-- mov [rdi], sil · inc rdi · dec rdx · jne 0x1000
structure Filling (dst : Region) (s t : MachineState) : Prop where
  status : t.status = .running 0x1000
  left : dst.Has (t.registers .rdi) (t.registers .rdx).toNat
  positive : 0 < (t.registers .rdx).toNat

theorem fill (dst : Region) (s : MachineState) (loaded : s.Holds code) (writes : s.kernel.Writes dst)
    (start : Filling dst s s) :
    Block s { registers := [.rdi, .rdx], memory := [dst] } (fun t => t.status = .running 0x100b) := by
  refine Block.loop (Filling dst s) (fun t => (t.registers .rdx).toNat) start fun cur kept inv => ?_
  have fits := dst.fits
  have byte : dst.Has (cur.registers .rdi) 1 := inv.left.part (Nat.le_refl _) (by rivet_arith [inv])
  rivet_step; rivet_step; rivet_step
  rivet_step if more
  · exact Block.done (Or.inl ⟨⟨by rivet_known,
      ⟨by rivet_arith [inv, fits, more], by rivet_arith [inv, fits, more]⟩,
      by rivet_arith [inv, more]⟩, by rivet_arith [inv]⟩)
  · exact Block.done
```

## Tactics

### `rivet_step`

Executes instructions at the current PC:
- `rivet_step` / `rivet_step as t` / `rivet_step if h` / `rivet_step as t if h`
- `rivet_step to <addr>` / `rivet_step to <addr> as t` — steps until PC is `<addr>` (follows conditional jumps whose condition simplifies to `True` or `False`; stops before undecided branches and system calls that may fail).

Details:
- Decodes from the code a hypothesis says the block's start holds: `loaded : s.Holds code` (or a public field of a `Prop` `structure` hypothesis), or `starts : Starts file layout args env stack s`.
- `as t` names the next state `t`, equations `t_status`, `t_registers`, `t_memory`, `t_kernel`, `t_files`, `t_zeroFlag`, `t_carryFlag`, `t_signFlag`, `t_overflowFlag`, `t_xmmRegisters`, and `t_code : t.code = s.code` (anonymous without `as`). Unused prior states are auto-cleared.
- Every instruction store introduces `mₙ` and `mₙ_def : mₙ = m.storeBytes p n (littleEndianAt v p)`.
- Conditional jumps (`jcc`) and the system calls that may fail (`read`, `write`, `readv`, `writev`, `lseek`, `ioctl`, `mmap`, `mprotect`, `munmap`) require `if h` (and only they allow it). A `jcc` produces goals `taken` (with `h`) and `fallthrough` (with `¬h`) as word comparisons. A system call produces its success goal and `failed`, each with what it learns of the return value as `h`. Unreachable branches get `h : False` (`exact h.elim`). `rivet_step to` automatically crosses conditional jumps whose condition simplifies to `True` or `False`; `iterate`, `repeat`, and `rivet_step to` never cross an undecided branch or a fallible system call.
- `ret` sets `status = .running (readBytes m rsp 8)`. An indirect `jmp` or `call` (`jmp rax`, `call [rip + slot]`) sets `status = .running` to its operand's value, read before `call` pushes (so `call [rsp - 8]` reads the old slot); a memory operand needs `Reads`. When that value is not a literal, state it before the next step: `have : t.status = .running 0x401000#64 := by ...`.
- `movaps` and `movdqa` (`aligned := true`) leave the goal `p.toNat % 16 = 0` for their address `p` unless it is decided; `movups` and `movdqu` need none.
- `syscall` dispatches on `rax`, which must trace back to a literal (e.g. `mov eax, 231` or `s.registers .rax = 231#64`). `exit_group` (231) sets `status = .exited ((t.registers .rdi).setWidth 8)` and ends execution (`exact Block.done`).
- `write` (1) assumes a returning call (no `SIGPIPE`/indefinite blocking, and no 0-byte return when `rdx > 0`). It needs `r.Has rsi rdx.toNat` and `Reads` (0-length writes need none); the descriptor is `d := (rdi).setWidth 32` (write literals as `1#32`). It sets `rax` to a fresh `ret` (use `rivet_step as u if h`, then `rename_i ret`) and `rcx`, `r11` to unknowns, and splits into `written`, `h : ret ≤ rdx ∧ ret ≤ 0x7ffff000#64 ∧ (rdx = 0#64 ∨ ret ≠ 0#64)` with `t.files d = (s.files d).put (readSlice s.memory rsi ret.toNat)`, and `failed`, `h : 0xfffffffffffff001#64 ≤ ret` with the files unchanged. To carry `readSlice m rsi ret.toNat` across later stores, state `have : r.Has rsi ret.toNat := has.part (Nat.le_refl _) (by rivet_arith [h])`; unequal symbolic descriptors close with `rivet_arith [ne]`. The block's change must list `.rax, .rcx, .r11` and `files := true` (`Contract.sysWrite`).
- `read` (0) assumes a returning call, as `write`, and a 0-byte return only at the end of the file (`unread = []`) or when `rdx = 0`. It needs `r.Has rsi rdx.toNat` and `Writes` (0-length reads need none); the descriptor is `d` as for `write`. It sets `rax`, `rcx`, `r11` as `write` does and splits into `read`, `h : ret ≤ rdx ∧ ret ≤ 0x7ffff000#64 ∧ ret.toNat ≤ (s.files d).unread.length ∧ (rdx = 0#64 ∨ (s.files d).unread = [] ∨ ret ≠ 0#64)` with `t.files d = (s.files d).consume ret.toNat`, and `failed`, `h : 0xfffffffffffff001#64 ≤ ret` with memory and files unchanged. Unless `rdx` is known to be 0, the `read` goal names a store `mₙ` of `rdx.toNat` bytes, `mₙ_def : mₙ = m.storeBytes rsi rdx.toNat (bytesAt ((s.files d).unread.take ret.toNat) rsi m)`: the bytes read, then the buffer as it was. To read them back, rewrite with `rw [t_memory, mₙ_def]` and apply `Memory.readSlice_stored` (giving `whole` from `ret.toNat ≤ unread.length`, `inside` from `ret ≤ rdx`, and `fits`). The block's change must list `.rax, .rcx, .r11`, the buffer's region, and `files := true` (`Contract.sysRead`).
- `writev` (20) is `write` of the `slices := iovecs s.memory rsi rdx.toNat` buffers listed by the `rdx.toNat` 16-byte `struct iovec`s at `rsi`: each `(address, length)`. It needs `rdx.toNat ≤ 1024`, the table readable (`r.Has rsi (16 * rdx.toNat)` and `Reads`), and every buffer readable (for a literal count, `iovecs` and `readSlices` unfold automatically and each buffer's access closes from its `r.Has` and `Reads`). It splits as `write` does, `written` with `h : ret.toNat ≤ total ∧ ret ≤ 0x7ffff000#64 ∧ (total = 0 ∨ ret ≠ 0#64)` for `total := (slices.map Prod.snd).sum` and `t.files d = (s.files d).put (readSlices s.memory slices ret.toNat)`, and `failed`. The block's change must list `.rax, .rcx, .r11` and `files := true` (`Contract.sysWritev`).
- `readv` (19) is `read` into the buffers of `slices`, listed as for `writev`, with the table readable and every buffer writable (`r.Has` and `Writes`). It splits as `read` does: `read` with `h : ret.toNat ≤ total ∧ ret ≤ 0x7ffff000#64 ∧ ret.toNat ≤ (s.files d).unread.length ∧ (total = 0 ∨ (s.files d).unread = [] ∨ ret ≠ 0#64)`, `t.files d = (s.files d).consume ret.toNat`, and memory `storeSlices m ((s.files d).unread.take ret.toNat) slices`: each buffer in turn takes the next of the bytes read and keeps what it held past them. For a literal count this unfolds to one `storeBytes b n (bytesAt bytes b rest)` per buffer, read back as for `read`. `failed` leaves memory and files unchanged. The block's change must list `.rax, .rcx, .r11`, each buffer's region, and `files := true` (`Contract.sysReadv`).
- `lseek` (8) models `SEEK_SET`, `SEEK_CUR` and `SEEK_END`: `(rdx).setWidth 32 ≤ 2#32`; the descriptor is `d` as for `write`. It splits into `sought`, `h : (s.files d).seek rsi.toInt ((rdx).setWidth 32) = some (pos, moved)` with `rax = BitVec.ofNat 64 pos` and `t.files d = moved` (`rivet_step as u if h`, then `rename_i pos moved`), and `failed`, `h : 0xfffffffffffff001#64 ≤ ret` with the files unchanged. On a known stream `sought` has `h : False` (`exact h.elim`); on a known regular file with literal operands `h` evaluates to `some (pos', file') = some (pos, moved)` (`obtain ⟨rfl, rfl⟩ := h`). The block's change must list `.rax, .rcx, .r11` and `files := true` (`Contract.sysLseek`).
- `ioctl` (16) models only `TIOCGWINSZ`: `(rsi).setWidth 32 = 0x5413#32`, with `r.Has rdx 8` and `Writes`. It splits into `ioctl` (no `h`) with `rax = 0` and 8 unknown bytes (`bytes : Memory`) stored at `rdx` (`mₙ_def : mₙ = m.storeBytes rdx 8 bytes`), and `failed` with `h` and memory unchanged; Linux fails with `-ENOTTY` for a descriptor that is not a terminal. The block's change must list `.rax, .rcx, .r11` and the buffer's region (`Contract.sysIoctl`).
- `set_tid_address` (218) never fails, so it needs no `if h`: it sets `rax`, `rcx`, `r11` to unknowns and does not read `rdi`. The block's change must list `.rax, .rcx, .r11` (`Contract.sysSetTidAddress`).
- `mmap` (9) models private anonymous memory: `r10 = 0x22#64` (`MAP_PRIVATE | MAP_ANONYMOUS`) and `rdx` one of `PROT_NONE`, `PROT_READ`, `PROT_READ | PROT_WRITE` (0, 1, 3), both read back to literals. With `size := ((rsi).toNat + 4095) / 4096 * 4096` (a literal when `rsi` is), it splits into `mapped`, `h : s.kernel.Mapped ret size ∧ (s.registers .r9 &&& 4095#64) = 0#64` (simplifying to `s.kernel.Mapped ret size` when `r9` is a page-aligned literal), where `ret` is the returned address (`rivet_step as t if h`, then `rename_i ret`), the `size` bytes at `ret` are zeroed (`mₙ_def : mₙ = m.storeBytes ret size (fun _ => 0)`) and `t.kernel = s.kernel.setAccess ret size access`; and `failed`, `h : 0xfffffffffffff001#64 ≤ ret`, with memory and kernel unchanged. `Kernel.Mapped` has fields `positive : 0 < size`, `low : 4096 ≤ ret.toNat`, `aligned : ret.toNat % 4096 = 0`, `below : ret.toNat + size ≤ 2^63` and `free : s.kernel.Free (Region.root ret size _)`: the new region places `ret` and is apart from every region the kernel mapped (`Contract.sysMmap`).
- `mprotect` (10) changes one page: `rdi` aligned, `rsi` rounding up to 4096, `rdx` as for `mmap`, and the page mapped and not executable. It splits into `reprotected` (no `h`) with `t.kernel = s.kernel.setAccess rdi 4096 access` and `rax = 0`, and `failed` with `h` and the kernel unchanged (`Contract.sysMprotect`).
- `munmap` (11) needs `rdi` aligned, a positive `size` (rounded as for `mmap`), `rdi.toNat + size ≤ 2^63` and no executable byte in it. It splits into `unmapped` (no `h`) with `t.kernel = s.kernel.setAccess rdi size .unmapped`, and `failed` with `h` and the kernel unchanged (`Contract.sysMunmap`).
- `arch_prctl` (158) models only `ARCH_SET_FS`: `rdi = 0x1002#64` and `rsi < 0x7ffffffff000#64` (below Linux's `TASK_SIZE_MAX`). It never fails, so it needs no `if h`: it sets `t.registers .fsBase = rsi` and `rax` to `0#64`, and `rcx`, `r11` to unknowns. The block's change must list `.rax, .rcx, .r11, .fsBase`; the kernel, memory and files are unchanged (`Contract.sysArchPrctl`).
- A block that runs `mmap` zeroes memory no region at its start names, so its change must be `.all`; `mprotect` and `munmap` change `rax`, `rcx`, `r11` and the kernel (`kernel := true`). Their side conditions close from what is read back: `Kernel.Mapped`'s fields are facts, so a buffer `mmap` returned can be passed to `mprotect` and `munmap` with nothing stated.
- Memory accesses require an in-bounds `r.Has p n` and that the kernel allows the access on `r`: a hypothesis `s.kernel.Reads r` / `s.kernel.Writes r` at the block's start, or an access `mmap` or `mprotect` set on a region `r` lies in (errors otherwise). Only `mmap`, `mprotect` and `munmap` change the kernel; Rivet reads it back through them. Other side conditions try `rfl`/`decide`/`assumption`, then a hypothesis or field read back the same way; any remainder becomes a subgoal.

### `rivet_call`

```lean
rivet_call lemma arg1 arg2 (precond := proof) as q
```

- Pass positional args up to (not including) the start state `s`. `Prop` preconditions, `loaded : s.Holds code` among them, are auto-proved via `rivet_known`; pass missing ones by name `(precond := proof)`.
- Named proofs are checked at the **current** state: use `by rivet_arith [...]` (which traces back to `s`), not a raw hypothesis about `s`.
- `as q` introduces end state `q`, `q_kept : q.Except prev c₁`, and `q_post : P q` (anonymous without `as`).
- If `P` is a disjunction (`A ∨ B`), splits into one goal per branch in order.

### `rivet_known`

Closes goals with no arithmetic and no search. Splits `∧`, `∀`, and `Prop` `structure`s; tries both sides of `∨` (provide witnesses for `∃`). After tracing values back to start, closes a subgoal if it:
- matches a hypothesis (or a `∀` hypothesis whose premises are in scope),
- is reflexive (`x = x`, `x ≤ x`) or a closed literal,
- resolves via region rules (`Has`, `Apart`, `Kernel.All` with `Reads`, `Writes` and `Free`, `Same`),
- or is `t.Holds code` when a hypothesis gives `u.Holds code` (or `Starts`) with `u.code` tracing to the same code.

### `rivet_arith [h₁, h₂, ...]`

Traces the goal and listed hypotheses back to start, then runs `lia +ac` using **only** the listed hypotheses.

- Splits `Prop` `structure` goals (e.g. `r.Has p n`) and `Prop` `structure` hypotheses (e.g. `inv`) into fields automatically.
- Never pass a `∀` lemma directly — instantiate it (`lemma x`).
- Supported: `+`, `-`, `* literal`, `<`/`≤`/`=`, `toNat`, `msb`, literals, `if`, `>>>`, `<<<`, `setWidth`, literal bitmasks (`x &&& 15#64`), `BitVec.ofNat w n` (when `n < 2^w`).
- Fixed 20,000-heartbeat budget (unchanged by `maxHeartbeats`). List only needed facts (extra `%`, `/`, or big `∨` can block `lia`). For nonlinear products `x * y`, run `generalize x * y = p at *` first.
- For unsupported ops (e.g. `toInt`, `signExtend`), tag rewrite lemmas `@[rivet]` (prove via `toNat`, not `bv_decide`). Built-in signed laws:
  ```lean
  attribute [rivet] BitVec.toInt_eq_toNat_cond BitVec.toNat_signExtend
  ```
- Avoid `bv_omega` inside `Block` proofs (rewrites the whole context, can hang, ignores `maxHeartbeats`). Fine in small standalone lemmas.

## Automatic Value Tracing

Rivet automatically traces `t.registers r`, `(t.registers r).setWidth k`, `t.xmmRegisters r`, `t.status`, flags, `t.kernel`, `t.files`, `t.files d`, `(t.files d).unread`, `t.code`, `readBytes m p n`, `readSlice m p n`, and `r.Same m t.memory` back through steps, disjoint stores, and unmodified nested-block fields to the block's start state (or the last nested block that modified them). A hypothesis `r.Same m m'` stops a `Same` trace at `m'`; when `m` is concrete (including ELF segments from `Starts`), literal reads at literal addresses in `r` evaluate directly to their constant bytes.

Any hypothesis (or public field of a `Prop` `structure` hypothesis) of the form `loc = expr` at the start state—or at the end of a nested block that modified `loc`—is substituted automatically:

```lean
structure Prepare (a : Args) (s : MachineState) : Prop where
  status : s.status = .running 0x4012cb
  output : readBytes s.memory (s.registers .rsp + 8#64) 8 = a.outputAddress
  rsp : s.registers .rsp = a.stackPointer - 16616#64
  capacity : (s.registers .rcx).setWidth 32 = a.outputCapacity
```

With `entry : Prepare a s` in scope, a store to `rsp + 96` resolves to `a.stackPointer - 16520#64`, `mov r10, [rsp+8]` sets `r10 = a.outputAddress`, and `rivet_arith` does not need `[entry.rsp]`.

Rules:
- Direction matters: `loc = expr` is substituted; `expr = loc` is ignored (goals work either way).
- First matching equality in scope wins (`structure` fields in order). Register equalities apply before memory reads, so `readBytes s.memory (s.registers .rsp + 8#64) 8 = ...` may precede `rsp = ...`, whereas a read through a pointer stored in memory must come after that slot.
- `s.registers .rcx = v` also resolves `(s.registers .rcx).setWidth 32`, not vice versa. An 8-byte read does not resolve a 4-byte read.
- Cyclic equalities (`rdi = rbx` after `rbx = rdi`) and equalities on intermediate stepped states are ignored. Mid-block `have` equalities apply to subsequent steps and tactics.
- Unfolds `abbrev`, `let`, and public `Prop` `structure` fields; never unfolds `def` or private fields.
- Quantified memory invariants (`∀` / `def`): prove a carry lemma from `r.Same m m'` once and apply `h.carry (by rivet_known)`.

## Memory & Regions

`Memory := BitVec 64 → Fin 256`. `m.storeBytes p n bytes` overwrites `[p.toNat, p.toNat + n)`. `readBytes m p n : BitVec (8 * n)` is little-endian. Both `readBytes` and `littleEndianAt` are opaque — use the lemmas below. `readSlice m p n : List (Fin 256)` is the `n` bytes at `p` in order (not opaque). `bytesAt bytes p rest : Memory` is `bytes` in order from `p` and, past them, `rest`.

### Regions

Name every region with `abbrev` (not `def`):
- `Region.root start len fits` — root region (`start.toNat + len ≤ 2^64`).
- `r.part offset len inside` — sub-region at `[r.base + offset, r.base + offset + len)`.
- Predicates: `r.Has p n` (`n` bytes at `p` are in `r`), `r.Apart r'` (disjoint), `r.Same m₁ m₂` (byte-equal on `r`), `k.All r test` (every byte of `r` has an access `test` allows), with `k.Reads r`, `k.Writes r` and `k.Free r` its `abbrev`s for `Access.readable`, `Access.writable` and `(· == .unmapped)`.

`Region.root` and `Region.part` are opaque: `rfl`/`dsimp`/`decide`/`omega` do not unfold `.base` or `.length` — rewrite with the accessor lemmas below. (`rivet_arith` auto-applies `Region.root_base` and length laws, but not `Region.part_base`.)

### What Rivet resolves automatically (literal offsets/sizes only)

- **Sub-regions of one root**: containment and `Apart` are checked numerically regardless of `.part` nesting.
- **Distinct roots**: state `r.Apart r'` and `s.kernel.Reads r` / `s.kernel.Writes r` on whole buffers/stack; sub-regions inherit them. A region a kernel holds `Free` is apart from one it holds mapped, when both are nonempty (a literal length, or a place `r.Has p n` of a literal `n > 0`): so each buffer `mmap` returns is apart from earlier buffers and from regions a hypothesis says the kernel maps, such as the stack.
- **The kernel**: an access set by `setAccess` on a region `q` placed by `q.Has p n` and filled by it decides `All` on parts of `q`, and passes `All` through when the new access also satisfies the test or the region is apart from `q`. Setting the same bytes consecutively keeps the second; setting an access a region already has changes nothing. So after `mmap`, `mprotect` and `munmap` of one buffer (or LIFO unmapping), `t.kernel = s.kernel` by `rivet_known`.
- **Bounds (`r.Has p n`)**:
  - `Region.root` automatically satisfies `r.Has start len`.
  - A literal-sized `r.Has base len` automatically covers literal-offset accesses inside `[base, base + len)` (narrowing to the exact `r.part` when `len` matches `r`'s length). With `r.Has base r.length` (or `r`'s length), `rivet_known` also proves `(r.part off k).Has (base + off) k` for any `off` and literal `k`.
  - Variable lengths (e.g. `capacity`) or computed pointers (`base + i`) need an explicit `have : r.Has p n := h.part ...` before stepping.
  - **First matching `r.Has` in scope wins**: if a broad region precedes a narrower sub-region, reads may bind to the broad region and fail disjointness against writes to another part of it.
- **Same-base pointers with literal offsets** (`rsp + 56#64` vs `rsp - 8#64`, or two literals): Rivet skips disjoint stores and extracts bytes from enclosing stores directly. Partial overlaps stop tracing.
- **Block frame coverage**: every store and every region in a nested `c₁.memory` must lie within a single region listed in the outer `c.memory` (adjacent regions do not combine).

### Lemmas

```lean
Region.fits r : r.base + r.length ≤ 2^64

-- h : r.Has p n
h.start  : r.base ≤ p.toNat
h.finish : p.toNat + n ≤ r.base + r.length
h.part (start : p.toNat ≤ q.toNat) (finish : q.toNat + k ≤ p.toNat + n) : r.Has q k

Region.root_has start len fits : (Region.root start len fits).Has start len
-- Place an access in a root with `(Region.root_has ..).part lo hi`.
-- Accessors (Region.root and Region.part are opaque):
-- Region.root_base (= start.toNat), Region.root_length (= len)
-- Region.part_base (= r.base + off), Region.part_length (= len)

Kernel.Writes.reads (w : k.Writes r) : k.Reads r

-- same : r.Same m₁ m₂
same.readSlice (h : r.Has p n) : readSlice m₁ p n = readSlice m₂ p n

readBytes_congr (same : readSlice m₁ p n = readSlice m₂ q n) :
  readBytes m₁ p n = readBytes m₂ q n

Memory.readSlice_storeBytes_outside m bytes
  (outside : addr.toNat + sz ≤ base.toNat ∨ base.toNat + len ≤ addr.toNat)
  (fits : addr.toNat + sz ≤ 2^64) :
  readSlice (m.storeBytes base len bytes) addr sz = readSlice m addr sz

Memory.readSlice_stored m rest
  (whole : bytes.length = sz) (inside : sz ≤ len) (fits : base.toNat + len ≤ 2^64) :
  readSlice (m.storeBytes base len (bytesAt bytes base rest)) base sz = bytes

Memory.readBytes_stored m val offset
  (start : p.toNat = stored.toNat + offset) (inside : offset + sz ≤ len)
  (fits : p.toNat + sz ≤ 2^64) :
  readBytes (m.storeBytes stored len (littleEndianAt val stored)) p sz = val.extractLsb' (8 * offset) (8 * sz)

readBytes_extract m p offset size total (inside : offset + size ≤ total) :
  readBytes m (p + BitVec.ofNat 64 offset) size = (readBytes m p total).extractLsb' (8 * offset) (8 * size)

readBytes_one  m p   : readBytes m p 1 = BitVec.ofNat 8 (m p).val
readBytes_succ m p n : readBytes m p (n + 1) = readBytes m (p + 1#64) n ++ BitVec.ofNat 8 (m p).val
```

Recipes:
- Rewrite at a named store step: `rw [t_memory, m₁_def]`
- Evaluate a read of constant bytes: `simp only [readBytes_succ, BitVec.of_length_zero]; decide`

## Machine, Contracts & Importer

- `MachineState`: `registers`, `xmmRegisters`, `signFlag`, `zeroFlag`, `carryFlag`, `overflowFlag`, `memory`, `kernel`, `files` (`BitVec 32 → File`: each descriptor's `File`), `status` (`ExecutionStatus.running addr | .exited code | .fault`; `code : BitVec 8` is the process's exit code). `s.returnAddress := readBytes s.memory (s.registers .rsp) 8`.
- `File`: `.stream unread written`, not seekable (a pipe: the bytes a `read` has yet to return and the bytes written), or `.regular bytes position`, seekable. `read`/`readv` advance it with `f.consume n`, `write`/`writev` write with `f.put out` (appended to a stream; over a regular file's bytes from its position, a gap past the end filled with zeros; writing nothing changes nothing), and `lseek` moves it with `f.seek offset whence : Option (Nat × File)` (`none` on a stream or for a position outside `[0, 2^63)`). `f.unread` is what the next `read` returns from (`bytes.drop position` for a regular file). Rivet applies `f.put [] = f`, `(f.put a).put b = f.put (a ++ b)`, `f.consume 0 = f`, `(f.consume a).consume b = f.consume (a + b)`, `(f.consume n).unread = f.unread.drop n`, and evaluates `unread`, `consume` and `seek` on a known `.stream` or `.regular`.
- `Access`: `.unmapped | .protNone | .readOnly | .readExec | .readWrite`, with tests `mapped`, `readable`, `writable`, `executable`. `Access.ofProtection p : Option Access` is the access `mmap` and `mprotect` give `PROT_*` `p`: `some` for 0, 1 and 3, read back to `.protNone`, `.readOnly`, `.readWrite`.
- `Kernel`: `{ access : BitVec 64 → Access }`. `k.setAccess p n a` gives the `n` bytes at `p` access `a`. An instruction faults on an access `Access.readable` / `Access.writable` does not allow; only `mmap`, `mprotect` and `munmap` change the kernel. `Kernel.Writes` implies `Kernel.Reads`.
- `Reg.fsBase` is the `%fs:` segment base, a 64-bit register like the others; only `arch_prctl` writes it. An `Address` with `fs := true` (an instruction with the `0x64` prefix, e.g. musl's `mov rax, fs:0x0`) adds it: `Address.evaluate_fs` reads `fs:0x0` back as `s.registers .fsBase`. `lea` with `%fs:` is not decoded.
- Syntax types: `Reg`, `Reg32`, `Reg16`, `Reg8`, `Xmm`, `XmmOp`, `Width`, `Address`, `Operand`, `Op`. `Op.jmp` and `Op.call` take an `Operand`: a direct branch is `.immediate target`. `Op.xmm op d s` is a register-to-register XMM operation, `d := op.result d s` (`XmmOp`: `xorps`, `punpcklbw`, `pshufd order`, `pshuflw order`); `Op.loadXmm` and `Op.storeXmm` carry `aligned : Bool`.
- `Code := BitVec 64 → Option (Fin 256)`. Handwritten bytes: `Code.ofBytes 0x1000 [0x53, 0xc3]`.
- Instruction specs: `Rivet.Contract.<op>` (`Contract.mov`, `Contract.add`, `Contract.cmp`, etc.). Note: `not` is `-x - 1`; `neg` is `0#w - x` with `Contract.sub`'s flags; `sar` is `x.sshiftRight n` (`OF` is `false` at count 1); `movsxd` is a sum with `if`; `div` (`Contract.div`, 32 or 64 bits) sets `rax`, `rdx` to `BitVec.ofNat 64` of the quotient and remainder of `dividend := hi.toNat * 2^w + lo.toNat` (`rdx:rax` at width `w`) by the operand, leaves every flag unknown, and needs `fits : hi < divisor` (no `#DE`; a zero divisor fails it). `Condition.notSign` (`jns`, `cmovns`, `setns`) is `!signFlag`.
- `Op.syscall` has one spec per system call (`Contract.sysExitGroup`, `Contract.sysWrite`, `Contract.sysRead`, `Contract.sysMmap`, `Contract.sysMprotect`, `Contract.sysMunmap`, `Contract.sysArchPrctl`, `Contract.sysSetTidAddress`, `Contract.sysIoctl`, `Contract.sysReadv`, `Contract.sysWritev`).
- `step`, `execute`, `ArbitraryChoices` define `Block` (proofs never call them).
- Importer:
  ```sh
  cargo run -p rivet-import -- ./prog --namespace F --output F.lean
  ```
  Generates `F.file`, `F.layout`, `F.layout_ok`, `F.code := F.file.code F.layout`, and per-segment `F.segment_<a>`, `F.region_<a>`, and `F.bytes_<a>`.

## Loader

- `Exe` (`{ size, pages }`): ELF bytes in 4096-byte little-endian base-256 `Nat` pages (`file.u8`/`.u16`/`.u32`/`.u64`).
- `file.layout : Option Layout` (`{ entry : BitVec 64, segments : List Segment }`): checks static non-PIE x86-64 ELF64 (`-z noexecstack`, W^X, ascending non-overlapping pages, `e_entry` in executable bytes). Check once: `theorem layout_ok : file.layout = some layout := by decide +kernel`.
- `Segment` (`vaddr`, `memsz`, `offset`, `filesz`, `writable`, `executable`): `segment.region` (mapped 4 KiB pages), `segment.bytes` (`[vaddr, vaddr + memsz)`), `segment.memory file` (file bytes + zero BSS).
- `file.phdr layout : Option (BitVec 64)`: where Linux puts the program headers (`AT_PHDR`) when the first segment's file bytes hold all of them and no other segment's hold `e_phoff`; `none` otherwise.
- `Starts file layout args env stack s`: start-state hypothesis (`args` is full `argv`, including `argv[0]`; `env` is `envp`; fields: `status`, `access`, `same`, `apart`, `stackWrites`, `stackPages`, `tableFits`, `argcBound`, `argc`, `argvNull`, `argv`, `envpNull`, `envp`, `auxv`, `aligned`), plus `starts.reads`, `starts.writes` and `starts.holds : s.Holds (file.code layout)`.
  - `argv`/`envp` strings are `StackString stack memory floor pointer bytes`: no NUL in `bytes`, on the stack at or above `floor` (the end of the pointer tables), followed by a NUL.
  - `auxv : ∃ entries, Auxv file layout base stack memory entries`: `(key, value)` pairs at `base` (just past `envp`'s NULL), nonzero keys, then a zero pair. `auxvValue entries key` is the last value for `key`, or 0. Fields `phdr` (when `file.phdr layout = some addr`), `phent` (56), `phnum`, `pagesz` (4096), `unprivileged` (real = effective uid/gid, `AT_SECURE` 0), `random` (16 bytes above the table), `execfn` (a `StackString` above the table).
- Pull `starts.reads`/`starts.writes`/`starts.same` onto the importer's `F.region_<a>` / `F.bytes_<a>` aliases:
  ```lean
  have writes : s.kernel.Writes F.region_403000 := starts.writes F.segment_403000 (by decide) rfl
  have same : F.bytes_403000.Same (F.segment_403000.memory F.file) s.memory :=
    starts.same F.segment_403000 (by decide)
  ```
- A whole-program theorem is `Block s .all Q` from `starts`: `rivet_step` reads the entry address and the code from it. Exit theorems pin `t.status = .exited _`.

```lean
theorem exit42 (args env : List (List (Fin 256))) (stack : Region) (s : MachineState)
    (starts : Starts Exit42.file Exit42.layout args env stack s) :
    Block s .all (fun t => t.status = .exited 42#8) := by
  rivet_step
  rivet_step
  rivet_step
  exact Block.done
```
