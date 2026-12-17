import ExactCVP.ReleaseTinyFrontRows

/-! # Cache residency and the adapter for the adjacency check -/

namespace CVPRelease.TinyFront

open LinftySVP.Algorithm (bits addressBits Memory Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open GramCore (Data Column)
open FlagLayout (Bases Layout Header)
open Edge (ExactRun)
open CVP.Parameters (Schedule)
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)

variable {a : Bases} {c : Schedule} {L m n w : ℕ} {D : ℤ}
  {X : Data m n} {y : Column m} {A : Spec.Basis m n} {t : Fin m → ℚ}
  {s u v : Memory}

/-- The outputs live across both the adapter and the comparison loop. -/
structure Resident (a : Bases) (X : Data m n) (y : Column m) (D : ℤ) (w : ℕ)
    (u : Memory) : Prop extends RawCache.Copied a.cols a.change (f a m n) u,
    RawCache.Next n (h a m n) u where
  scores : Scores a X y u
  original : GramRAM.Packed u a.cols X y
  gram : GramRAM.Packed u (f a m n) (GramCore.run X y n).cols (GramCore.run X y n).target
  materialized : CacheRAM.Materialized (h a m n) (GramRebase.cache D X y) u
  fits : Edge.RegionFits u (h a m n) (CacheRAM.cells n) (GramActual.field m n w)
  clean : Guest.Clean (d a m n) u
  index : u 247 = 0
  zero : u 255 = 0

theorem resident (lay : Layout L m n a) (pos : 0 < n) (rows : Rows a X y D s)
    (out : RawCache.Output a.cols a.change (f a m n) D X y w s u)
    (fr : SameOutside (RawCache.writes (f a m n) m n) s u) : Resident a X y D w u :=
  ⟨out.toCopied, out.toNext, rows.preserved lay pos fr, out.source, out.gram,
    out.materialized, out.fits, out.clean,
    (out.header _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans rows.index,
    (out.header _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans rows.zero⟩

theorem materialized_keep {p : ℕ} {C : LevelReuse.Cache n} (high : 257 ≤ p)
    (mat : CacheRAM.Materialized p C s) (fr : ∀ i, 257 ≤ i → u i = s i) :
    CacheRAM.Materialized p C u := by
  have ht : 257 ≤ CacheRAM.targets p n := high.trans (Nat.le_add_right ..)
  have hd : 257 ≤ CacheRAM.diagonals p n := ht.trans (Nat.le_add_right ..)
  have hp : 257 ≤ CacheRAM.predecessors p n := hd.trans (Nat.le_add_right ..)
  have he : 257 ≤ CacheRAM.denominator p n := hp.trans (Nat.le_add_right ..)
  exact ⟨fun i j => (fr _ (by omega)).trans (mat.entries i j),
    fun i => (fr _ (ht.trans (Nat.le_add_right ..))).trans (mat.target i),
    fun i => (fr _ (hd.trans (Nat.le_add_right ..))).trans (mat.diag i),
    fun i => (fr _ (hp.trans (Nat.le_add_right ..))).trans (mat.prev i),
    (fr _ he).trans mat.den, mat.positive⟩

theorem Resident.keep (r : Resident a X y D w s) (lay : Layout L m n a) (pos : 0 < n)
    (regs : ∀ j, 230 ≤ j → j ≤ 255 → u j = s j)
    (high : ∀ j, 257 ≤ j → u j = s j) : Resident a X y D w u := by
  have reg := regions lay pos
  have hx := lay.colsHigh
  have hf := (raw_layout lay).highFree
  have hh : 257 ≤ h a m n := le_trans (by decide) reg.cacheHigh
  have hd : 257 ≤ d a m n := hh.trans (Nat.le_add_right ..)
  refine ⟨⟨(regs _ (by decide) (by decide)).trans r.cols,
    (regs _ (by decide) (by decide)).trans r.change,
    (regs _ (by decide) (by decide)).trans r.free⟩,
    ⟨(regs _ (by decide) (by decide)).trans r.rank,
    (regs _ (by decide) (by decide)).trans r.cache,
    (regs _ (by decide) (by decide)).trans r.dest⟩,
    r.scores.keep lay reg (regs _ (by decide) (by decide)) (regs _ (by decide) (by decide))
      (fun j hj _ => high j hj),
    packed_keep (by omega) r.original high, packed_keep (by omega) r.gram high,
    materialized_keep hh r.materialized high, ?_,
    fun j hj => (high j (hd.trans hj)).trans (r.clean j hj),
    (regs _ (by decide) (by decide)).trans r.index, (regs _ (by decide) (by decide)).trans r.zero⟩
  intro j hj
  rw [high _ (by omega)]
  exact r.fits j hj

/-- The size of the two streams read by AdjCheck follows from the stored
region bound of RawCache. No extra size input is needed. -/
theorem Resident.streams (r : Resident a X y D w s) :
    AdjCheck.Fits (GramActual.field m n w) (GramRebase.cache D X y) :=
  AdjCheck.cacheBits_le.mp (AdjCheck.cacheBits_region r.materialized r.fits)

structure Args (a : Bases) (m n : ℕ) (v : Memory) : Prop where
  count : v 210 = (n : ℤ)
  checkBase : v 211 = (h a m n : ℤ)
  rhsBase : v 213 = ((h a m n + n*n : ℕ) : ℤ)
  next : v 216 = (d a m n : ℤ)
  matrix : v 218 = (h a m n : ℤ)

structure Ready (a : Bases) (X : Data m n) (y : Column m) (D : ℤ) (w : ℕ)
    (v : Memory) : Prop extends Resident a X y D w v, Args a m n v

theorem Ready.input (r : Ready a X y D w s) :
    AdjCheck.Input (h a m n) (GramRebase.cache D X y) s :=
  ⟨r.count, r.checkBase, r.materialized⟩

theorem check_safe {W : Window} {p : ℕ} (high : 257 ≤ p)
    (top : p + CacheRAM.cells n ≤ W.hi) (args : RawCache.Next n p s) (zero : s 255 = 0) :
    safeBlock W checkOps s := by
  have dest : bits ((p : ℤ) + ↑(CacheRAM.cells n)) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word top
  unfold CacheRAM.cells at top
  have base : addressBits p ≤ (W.env 0).width := address_word (i := p) (by omega)
  have wn : addressBits n ≤ (W.env 0).width := address_word (i := n) (by omega)
  have sq : bits ((n : ℤ)*n) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul]
    exact address_word (i := n*n) (by omega)
  simp [checkOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
    memoryAddresses, Finsupp.update_apply, zero, args.rank, args.cache, args.dest,
    base, wn, sq, dest, show bits (0 : ℤ) = 0 from rfl]
  omega

theorem Resident.after_adapter (r : Resident a X y D w s) (lay : Layout L m n a)
    (pos : 0 < n) (fr : SameOutside checkWrites s u) : Resident a X y D w u := by
  apply r.keep lay pos
  · intro j lo _
    exact fr j (by simp only [checkWrites, Finset.mem_insert, Finset.mem_singleton]; omega)
  · intro j lo
    exact fr j (by simp only [checkWrites, Finset.mem_insert, Finset.mem_singleton]; omega)

theorem check_exact (lay : Layout L m n a) (pos : 0 < n) (r : Resident a X y D w s) :
    ∃ u, ExactRun (window a m n w) (block checkOps) s u 6 checkWrites ∧ Ready a X y D w u := by
  have l := check_layout lay pos w
  have safe := check_safe l.high l.top r.toNext r.zero
  have wr : writesIn checkWrites checkOps s := by
    simp [checkOps, writesIn, checkWrites, Named.Op.lower, writeAddress]
  have path := ExactRun.ofBlock checkOps safe wr
  refine ⟨_, path, r.after_adapter lay pos path.frame, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [checkOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      r.rank, r.cache, r.dest, r.zero, d, RawCache.dest, h]

theorem Ready.keep (r : Ready a X y D w s) (lay : Layout L m n a) (pos : 0 < n)
    (fr : SameOutside AdjCheck.writes s u) : Ready a X y D w u := by
  have same (j : ℕ) (lo : 230 ≤ j) (hi : j ≤ 255) : u j = s j :=
    fr _ (by rw [AdjCheck.mem_writes]; omega)
  exact ⟨r.toResident.keep lay pos same (AdjCheck.protected_words fr).2.2.2,
    (fr _ (by decide)).trans r.count, (fr _ (by decide)).trans r.checkBase,
    (fr _ (by decide)).trans r.rhsBase, (fr _ (by decide)).trans r.next,
    (fr _ (by decide)).trans r.matrix⟩

/-- Observe the square through 218 with the actual stride in 210. -/
def coefficients (v : Memory) (n : ℕ) : Backsolve.Table n :=
  fun i j => v ((v 218).toNat + i.val * (v 210).toNat + j.val)

/-- Observe the right hand side through 213. -/
def rhs (v : Memory) (n : ℕ) : Backsolve.Vec n := fun i => v ((v 213).toNat + i.val)

theorem Ready.stored (r : Ready a X y D w s) :
    coefficients s n = (GramRebase.cache D X y).entries ∧
    rhs s n = (GramRebase.cache D X y).target := by
  constructor
  · funext i j
    rw [coefficients, r.matrix, r.count, Int.toNat_natCast, Int.toNat_natCast]
    exact r.materialized.entries i j
  · funext i
    rw [rhs, r.rhsBase, Int.toNat_natCast]
    exact r.materialized.target i

theorem Ready.backsolve (r : Ready a X y D w s) (rep : GramRebase.Represents X y D A t)
    (full : LinearIndependent ℚ A.col) :
    Backsolve.Target (coefficients s n) (rhs s n) A t := by
  rw [r.stored.1, r.stored.2]
  exact rep.read full

theorem Ready.raw_backsolve (r : Ready a X y D w s) (rep : GramRebase.Represents X y D A t)
    (full : LinearIndependent ℚ A.col) :
    Backsolve.Target (RawCache.coefficients s n) (RawCache.rhs s n) A t := by
  have tab : RawCache.coefficients s n = coefficients s n := by
    funext i j
    rw [RawCache.coefficients, coefficients, r.rank, r.cache, r.count, r.matrix]
  have vec : RawCache.rhs s n = rhs s n := by
    funext i
    rw [RawCache.rhs, rhs, r.rank, r.cache, r.rhsBase, Int.toNat_natCast, Int.toNat_natCast,
      Int.toNat_natCast, CacheRAM.targets]
  rw [tab, vec]
  exact r.backsolve rep full

#print axioms resident
#print axioms Resident.keep
#print axioms Resident.streams
#print axioms check_safe
#print axioms check_exact
#print axioms Ready.keep
#print axioms Ready.backsolve
#print axioms Ready.raw_backsolve
end CVPRelease.TinyFront
