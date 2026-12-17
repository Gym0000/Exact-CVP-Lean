import ExactCVP.ReleaseChunksCode

/-! The three straight-line portions of the streaming program. -/

namespace CVPRelease.Chunks

open CVP.BlockSearch
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

variable {w : Window} {m u : Memory} {src dst N T : ℕ}

theorem Exact.mono {t : Text} {k : ℕ} {E F : Finset ℕ}
    (path : Exact w t m u k E) (sub : E ⊆ F) : Exact w t m u k F :=
  ⟨path.steps, path.frame.mono sub, prefixIn_mono path.writes sub⟩

/-- Addresses reserved for the interface, scalar result, working registers,
and control. No whole bank needs to be reserved for the two arrays. -/
def reserved : Finset ℕ := rg 20 6 ∪ {256} ∪ rg 200 6

theorem mem_reserved {a : ℕ} :
    a ∈ reserved ↔ (20 ≤ a ∧ a < 26 ∨ a = 256) ∨ 200 ≤ a ∧ a < 206 := by
  simp only [reserved, Finset.mem_union, mem_rg, Finset.mem_singleton]

/-- Either ordering of the two intervals is allowed. Endpoints are exclusive. -/
structure Layout (w : Window) (src dst N T : ℕ) : Prop where
  room : 256 < w.hi
  srcEnd : src + N ≤ w.hi
  dstEnd : dst + T ≤ w.hi
  srcFree : ∀ i < N, src + i ∉ reserved
  dstFree : ∀ i < T, dst + i ∉ reserved
  sep : apart src N dst T

/-- The usual heap layout discharges the register separation conditions. -/
theorem Layout.above (hs : 256 < src) (hd : 256 < dst)
    (sn : src + N ≤ w.hi) (dt : dst + T ≤ w.hi) (sep : apart src N dst T) :
    Layout w src dst N T := by
  refine ⟨by omega, sn, dt, ?_, ?_, sep⟩ <;>
    intro i _ <;> rw [mem_reserved] <;> omega

theorem Layout.source_outside (lay : Layout w src dst N T) {i : ℕ} (hi : i < N) :
    src + i ∉ copyWrites dst T := by
  have free := lay.srcFree i hi
  have sep := lay.sep
  unfold apart at sep
  rw [mem_reserved] at free
  rw [mem_copyWrites]
  omega

theorem Layout.args_outside (lay : Layout w src dst N T) {a : ℕ}
    (lo : 200 ≤ a) (hi : a < 206) : a ∉ copyWrites dst T := by
  rw [mem_copyWrites]
  rintro (regs | ⟨l, r⟩)
  · omega
  · have bad := lay.dstFree (a - dst) (by omega)
    rw [Nat.add_sub_of_le l, mem_reserved] at bad
    omega

/-- Exact live register values between iterations. -/
structure Live (m : Memory) (left off out : ℕ) : Prop where
  one : m 20 = 1
  remaining : m 21 = (left : ℤ)
  offset : m 22 = (off : ℤ)
  pointer : m 23 = (out : ℤ)

/-- Four initial instructions use only the descriptor. In particular the
multiplication result is already strictly below the source length. -/
theorem init_exact (hN : 0 < N) (hT : 0 < T) (b : Fin (blocks N T))
    (lay : Layout w src dst N T) (args : Args m src dst N T b.val) :
    ∃ u, Exact w (block initOps) m u 4 (rg 20 6) ∧ Live u T (cursor b 0) dst := by
  have room := lay.room
  have endD := lay.dstEnd
  have endS := lay.srcEnd
  have hb := b.isLt.trans_le (block_count_bounds hN hT).2
  have wb : addressBits b.val ≤ (w.env 0).width := address_word (i := b.val) (by omega)
  have wt : addressBits T ≤ (w.env 0).width := address_word (i := T) (by omega)
  have wd : addressBits dst ≤ (w.env 0).width := address_word (i := dst) (by omega)
  have one : bits (1 : ℤ) ≤ (w.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock w initOps m := by
    simp [initOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, args.index, args.size, args.target, wb, wt, wd, one]
    omega
  have writes : writesIn (rg 20 6) initOps m := by
    simp [initOps, writesIn, Named.Op.lower, Op.writeAddress]
  refine ⟨_, Exact.ofBlock initOps safe writes, ?_⟩
  constructor <;> simp [initOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
    args.index, args.size, args.target, cursor_zero hN hT]

/-- One load from precisely `src + off`, and one store at `out`.
No hypothesis concerns the old destination or the two temporary registers. -/
theorem fetch_exact {off out left : ℕ} {x : ℤ}
    (room : 256 < w.hi) (sEnd : src + off < w.hi) (dEnd : out < w.hi)
    (sFree : src + off ∉ reserved) (dFree : out ∉ reserved)
    (ptr : m 200 = (src : ℤ)) (live : Live m left off out)
    (word : m (src + off) = x) (width : bits x ≤ (w.env 0).width) :
    ∃ u, Exact w (block fetchOps) m u 3 (insert out (rg 20 6)) ∧
      Live u left off out ∧ u out = x ∧ u 24 = ((src + off : ℕ) : ℤ) ∧ u 25 = x := by
  rw [mem_reserved] at sFree dFree
  have ne : src + off ≠ 24 := by omega
  have ws : addressBits src ≤ (w.env 0).width := address_word (i := src) (by omega)
  have wi : addressBits off ≤ (w.env 0).width := address_word (i := off) (by omega)
  have wa : bits ((src : ℤ) + off) ≤ (w.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word sEnd.le
  have wd : addressBits out ≤ (w.env 0).width := address_word dEnd.le
  have eff : ((src : ℤ) + off).toNat = src + off := by omega
  have safe : safeBlock w fetchOps m := by
    simp [fetchOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      operands, memoryAddresses, Finsupp.update_apply, ptr, live.offset, live.pointer, ne,
      word, width, ws, wi, wa, wd, eff]
    omega
  have writes : writesIn (insert out (rg 20 6)) fetchOps m := by
    simp [fetchOps, writesIn, Named.Op.lower, Op.writeAddress, Op.eval,
      Finsupp.update_apply, live.pointer]
  refine ⟨_, Exact.ofBlock fetchOps safe writes, ?_⟩
  have n20 : 20 ≠ out := by omega
  have n21 : 21 ≠ out := by omega
  have n22 : 22 ≠ out := by omega
  have n23 : 23 ≠ out := by omega
  have n24 : 24 ≠ out := by omega
  have n25 : 25 ≠ out := by omega
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp [fetchOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, live.one,
      live.remaining, live.offset, live.pointer, ptr, eff, ne, word, n20, n21, n22, n23, n24, n25]

/-- Advance the clamped offset, output pointer and countdown in five steps.
The increment before the division can reach `N` but never exceeds it. -/
theorem advance_exact {left i out : ℕ} (hN : 0 < N) (b : Fin (blocks N T))
    (room : 256 < w.hi) (hn : N ≤ w.hi) (hl : left + 1 ≤ w.hi) (ho : out < w.hi)
    (len : m 202 = (N : ℤ)) (live : Live m (left + 1) (cursor b i) out) :
    ∃ u, Exact w (block advanceOps) m u 5 (rg 20 6) ∧
      Live u left (cursor b (i + 1)) (out + 1) := by
  have hi := cursor_lt hN b i
  have one : bits (1 : ℤ) ≤ (w.env 0).width := address_word (i := 1) (by omega)
  have wn : addressBits N ≤ (w.env 0).width := address_word hn
  have wi : addressBits (cursor b i) ≤ (w.env 0).width := address_word (hi.le.trans hn)
  have ws : bits ((cursor b i : ℤ) + 1) ≤ (w.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word (hi.trans_le hn)
  have wq : bits (((cursor b i : ℤ) + 1) / (N : ℤ)) ≤ (w.env 0).width := by
    rw [← Int.natCast_succ, ← Int.natCast_ediv]
    exact address_word ((Nat.div_le_self _ _).trans (hi.trans_le hn))
  have wl : bits ((left : ℤ) + 1) ≤ (w.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word hl
  have wo : addressBits out ≤ (w.env 0).width := address_word ho.le
  have safe : safeBlock w advanceOps m := by
    simp [advanceOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      operands, memoryAddresses, Finsupp.update_apply, len, live.one, live.remaining,
      live.offset, live.pointer, one, wn, wi, ws, wq, wl, wo]
    omega
  have writes : writesIn (rg 20 6) advanceOps m := by
    simp [advanceOps, writesIn, Named.Op.lower, Op.writeAddress]
  refine ⟨_, Exact.ofBlock advanceOps safe writes, ?_⟩
  constructor <;> simp [advanceOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
    live.one, live.remaining, live.offset, live.pointer, len, cursor_step hN]

end CVPRelease.Chunks
