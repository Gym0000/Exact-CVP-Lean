import ExactCVP.ReleasePickScanAdapter

/-! # Projected suffix directly from the row-major integer cache -/

namespace CVPRelease.PickScan

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)

open LevelReuse (Cache prepare)
open CVPBase

variable {m n h i row prev : ℕ} {p : Fraction} {s : ℚ}
  {u : Memory} {A : Spec.Basis m n} {y : Fin m → ℚ}

/-- The offset h counts columns already removed. Only the two bases and
length change at a suffix. No shifted array is needed in memory. -/
def diagonal (row prev n h : ℕ) : Arrays :=
  ⟨row + h*(n+1), n+1, prev+h, 1⟩

def pivots (C : Cache n) (h : ℕ) (j : Fin (n-h)) : Fraction :=
  let k := Pick.offset h j
  ⟨C.entries k k, C.before k⟩

theorem diag_address (row prev n h : ℕ) (j : Fin (n-h)) :
    let k := Pick.offset h j
    (diagonal row prev n h).num j.val = row + k.val*n + k.val ∧
    (diagonal row prev n h).den j.val = prev+k.val := by
  dsimp only [diagonal, Arrays.num, Arrays.den, Pick.offset]
  constructor <;> ring

theorem diag_apart (hr : 256 < row) (hb : 256 < prev) (n h : ℕ) :
    Apart (diagonal row prev n h) (n-h) cacheWrites := by
  constructor <;> intro j <;>
    simp only [cacheWrites, Finset.mem_insert, mem_pair, diagonal, Arrays.num, Arrays.den] <;>
    omega

theorem pivot_exact (full : LinearIndependent ℚ A.col) (y : Fin m → ℚ)
    (h : ℕ) (j : Fin (n-h)) :
    let C := prepare A y
    Represents (pivots C h j)
      (Pick.suffixData (gsLengthSq A) h j * (C.denominator : ℚ)^2) := by
  intro C
  let k := Pick.offset h j
  obtain ⟨pos, before, e, eq, _⟩ := LevelReuse.raw y full k
  refine ⟨e.le, before, ?_⟩
  change (C.entries k k : ℚ) / C.before k = gsLengthSq A k * (C.denominator : ℚ)^2
  have nz : (C.denominator : ℚ)^2 ≠ 0 := pow_ne_zero _ (Int.cast_ne_zero.mpr pos.ne')
  rw [← div_eq_iff nz, div_div]
  exact eq

/-- Caller-facing contract for the cache. The descriptor points to the
first surviving diagonal word and the first surviving before word. -/
structure Prepared (C : Cache n) (row prev h : ℕ) (p : Fraction) (i : ℕ) (u : Memory) : Prop where
  descriptor : WordsAt u 200 [↑(row+h*(n+1)), ↑(n+1), ↑(prev+h), 1, ↑(n-h), ↑n,
    ↑(Pick.N n), ↑(power n i)]
  fields : WordsAt u 209 [p.den, C.denominator, p.num]
  matrix : ∀ j k : Fin n, u (row+j.val*n+k.val) = C.entries j k
  before : ∀ j : Fin n, u (prev+j.val) = C.before j

theorem Prepared.input {C : Cache n} (c : Prepared C row prev h p i u) :
    CacheInput (pivots C h) (diagonal row prev n h) p n i C.denominator u := by
  have desc := And.intro c.descriptor c.fields
  simp only [wordsAt_cons, wordsAt_nil, and_true] at desc
  obtain ⟨⟨nb, ns, db, ds, len, rank, dy, pow⟩, den, scale, num⟩ := desc
  refine ⟨⟨nb, ns, db, ds, len, ?_, ?_⟩, rank, dy, pow, num, den, scale⟩
  · intro j
    rw [(diag_address row prev n h j).1]
    exact c.matrix _ _
  · intro j
    rw [(diag_address row prev n h j).2]
    exact c.before _

theorem Prepared.frame {C : Cache n} {v : Memory} (hr : 256 < row) (hb : 256 < prev)
    (c : Prepared C row prev h p i u) (fr : SameOutside cacheWrites u v) :
    Prepared C row prev h p i v := by
  have keep (r : ℕ) (high : 256 < r) : v r = u r :=
    fr r (by simp only [cacheWrites, Finset.mem_insert, mem_pair]; omega)
  have fields := And.intro c.descriptor c.fields
  simp only [wordsAt_cons, wordsAt_nil, and_true] at fields
  obtain ⟨⟨nb, ns, db, ds, len, rank, dy, pow⟩, den, scale, num⟩ := fields
  refine ⟨?_, ?_, fun j k => (keep _ (by omega)).trans (c.matrix j k),
    fun j => (keep _ (by omega)).trans (c.before j)⟩
  · simp only [wordsAt_cons, wordsAt_nil, and_true]
    exact ⟨(fr _ (by decide)).trans nb, (fr _ (by decide)).trans ns,
      (fr _ (by decide)).trans db, (fr _ (by decide)).trans ds,
      (fr _ (by decide)).trans len, (fr _ (by decide)).trans rank,
      (fr _ (by decide)).trans dy, (fr _ (by decide)).trans pow⟩
  · simp only [wordsAt_cons, wordsAt_nil, and_true]
    exact ⟨(fr _ (by decide)).trans den, (fr _ (by decide)).trans scale,
      (fr _ (by decide)).trans num⟩

def cacheWindow (C : Cache n) (row prev h : ℕ) (p : Fraction) (i : ℕ) :=
  window (diagonal row prev n h) (n-h) (pairWidth (cacheBits (pivots C h) p n i C.denominator))

theorem prepared_run (full : LinearIndependent ℚ A.col) (hr : 256 < row) (hb : 256 < prev)
    (hs : Represents p s) (c : Prepared (prepare A y) row prev h p i u) :
    let xs := Pick.suffixData (gsLengthSq A) h
    Runs (cacheWindow (prepare A y) row prev h p i) cachePair u
      (2+visitsCost xs s n i) cacheWrites
      (fun v => Output xs s n i v ∧ Prepared (prepare A y) row prev h p i v) := by
  have pos : 0 < (prepare A y).denominator := by
    change (0 : ℤ) < Twice.inputDen A y
    rw [Twice.inputDen_eq]
    exact Int.natCast_pos.mpr (CVPBase.Distance.denominator_pos A y)
  exact (cache_run (tight ..) le_rfl (diag_apart hr hb n h) (pivot_exact full y h)
    hs pos c.input).result fun _ fr out => ⟨out.1, c.frame hr hb fr⟩

theorem prepared_placed {entry : State} (full : LinearIndependent ℚ A.col)
    (hr : 256 < row) (hb : 256 < prev) (hs : Represents p s)
    (c : Prepared (prepare A y) row prev h p i entry.mem) (live : entry.halted = false) :
    let xs := Pick.suffixData (gsLengthSq A) h
    ∃ z fuel, (Output xs s n i z.mem ∧ Prepared (prepare A y) row prev h p i z.mem) ∧
      ∀ P, At P entry.pc (fragment ctl (lowered cachePair) entry.pc) →
      ∀ L, entry.pc+70 ≤ L → Execution (cacheWindow (prepare A y) row prev h p i)
        cachePair cacheWrites P entry z fuel (2+visitsCost xs s n i) L := by
  intro xs
  apply placed cache_checked _ _ (prepared_run full hr hb hs c) live
  · rw [cache_size]
    change 70 ≤ cells (diagonal row prev n h) (n-h)
    unfold cells
    omega
  · intro r hit
    simp only [cacheWrites, Finset.mem_insert, mem_pair] at hit
    omega

#print axioms diagonal
#print axioms pivots
#print axioms cacheWindow
#print axioms prepared_run
#print axioms prepared_placed

end CVPRelease.PickScan
