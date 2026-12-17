import ExactCVP.ReleaseCacheRAMRun

/-! # The flat representation, all cuts and uniform output sizes -/

namespace CVPRelease.CacheRAM

open LinftySVP.Algorithm (bits addressBits Memory State Program)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column Table dot basis)
open GramRAM (Packed Small DotInput DotLayout GramLayout dotText dotTicks dotWrites
  dotWidth dot_bits dot_fits dot_exact mem_dotWrites Placed code)
open Edge (ExactRun RowAt Fits)

variable {W : Window} {s u : Memory} {p q a m n w k : ℕ} {D : ℤ}
  {X : Data m n} {y : Column m} {S : Table m n}

variable {C : LevelReuse.Cache n}

/-- The row-major square in the library matrix encoding. -/
def square (C : LevelReuse.Cache n) := zm (m := n) (d := n) C.entries

/-- The exact order of all the output words. -/
def words (C : LevelReuse.Cache n) :=
  square C ++
    (vw C.target ++ (vw (fun i => C.entries i i) ++ (vw C.before ++ [C.denominator])))

theorem square_length (C : LevelReuse.Cache n) :
    (square C).length = n*n :=
  ShearRAM.matrix_length (Matrix.of C.entries)

theorem words_length (C : LevelReuse.Cache n) : (words C).length = cells n := by
  simp only [words,List.length_append,square_length,vw,List.length_ofFn,
    List.length_cons,List.length_nil,cells]
  omega

theorem Materialized.flat (h : Materialized a C u) :
    WordsAt u a (words C) := by
  rw [words,ShearRAM.words_append,square_length,ShearRAM.words_append,
    ShearRAM.words_append,ShearRAM.words_append]
  simp only [vw,List.length_ofFn]
  refine ⟨Edge.tableAt_iff_words.mp h.entries,Edge.rowAt_iff_words.mp h.target,
    Edge.rowAt_iff_words.mp h.diag,Edge.rowAt_iff_words.mp h.prev,?_⟩
  exact (wordsAt_cons ..).mpr ⟨h.den,wordsAt_nil _ _⟩

theorem Materialized.predecessor (h : Materialized a (LevelReuse.extract D X y S) u)
    (i : Fin n) :
    u (predecessors a n+i.val) = GramInteger.scale X S i.val i.isLt.le ∧
    u (predecessors a n+i.val) =
      if i.val = 0 then 1 else u (diagonals a n+(i.val-1)) := by
  refine ⟨h.prev i,?_⟩
  rw [h.prev]
  obtain ⟨j,hj⟩ := i
  cases j with
  | zero => rfl
  | succ j =>
    have ej := h.diag ⟨j,by omega⟩
    exact ej.symm

/-- Freezing suffices even when a pivot vanishes. -/
theorem scale_at_cut (X : Data m n) (y : Column m) (hk : k ≤ n) :
    GramInteger.scale X (GramCore.run X y n) k hk = (GramCore.run X y k).denom := by
  cases k with
  | zero => rfl
  | succ j =>
    let i : Fin n := ⟨j,hk⟩
    change dot ((GramCore.run X y n).cols i) (X i) =
      (GramCore.run X y (i.val+1)).denom
    rw [GramInteger.run_frozen X y (j := i) le_rfl i.isLt.le, GramCore.run_succ]
    rfl

/-- The predecessor array covers cuts 0 to n-1. Register 38 covers the last cut,
including the empty basis. -/
def cutAddress (a n k : ℕ) := if k < n then predecessors a n+k else 38

theorem Built.cut (h : Built p q a D X y (GramCore.run X y n) u) (hk : k ≤ n) :
    u (cutAddress a n k) = GramInteger.scale X (GramCore.run X y n) k hk ∧
    u (cutAddress a n k) = (GramCore.run X y k).denom := by
  suffices eq : u (cutAddress a n k) = GramInteger.scale X (GramCore.run X y n) k hk from
    ⟨eq,eq.trans (scale_at_cut X y hk)⟩
  rw [cutAddress]
  split
  next lt => exact h.cache.prev ⟨k,lt⟩
  next ge =>
    have : k = n := by omega
    subst k
    exact h.finalScale

theorem Built.frozen (h : Built p q a D X y (GramCore.run X y n) u) (i : Fin n) :
    RowAt u (p+i.val*m) ((GramCore.run X y i.val).cols i) ∧
    (∀ j : Fin n, u (a+i.val*n+j.val) = dot ((GramCore.run X y i.val).cols i) (X j)) ∧
    u (targets a n+i.val) = dot ((GramCore.run X y i.val).cols i) y ∧
    u (diagonals a n+i.val) = (GramCore.run X y (i.val+1)).denom := by
  have eq := GramInteger.run_frozen X y (j := i) le_rfl i.isLt.le
  rw [← eq]
  exact ⟨h.ys.col i,h.cache.entries i,h.cache.target i,
    (h.cache.diag i).trans (scale_at_cut X y i.isLt)⟩

theorem Built.determinant (h : Built p q a D X y (GramCore.run X y n) u)
    (ind : LinearIndependent ℚ (basis X).col) (hk : k ≤ n) :
    (u (cutAddress a n k) : ℚ) = CVPBase.prefixGramDet (basis X) k hk ∧
    0 < u (cutAddress a n k) := by
  rw [(h.cut hk).1]
  have eq := (GramInteger.run_correct ind y le_rfl).scale_eq hk
  refine ⟨eq,?_⟩
  rw [← Int.cast_pos (R := ℚ),eq]
  exact GramInteger.prefix_pos ind hk

/-- The determinant estimate also bounds the actual signed pairings, including
every partial dot sum, independently of how many stages ran. -/
theorem Built.bounds (h : Built p q a D X y (GramCore.run X y n) u)
    (ind : LinearIndependent ℚ (basis X).col) (small : Small w X y) :
    let B := GramInteger.storeBits m n w
    (∀ i j : Fin n, bits (u (a+i.val*n+j.val)) ≤ B) ∧
    (∀ i : Fin n, bits (u (targets a n+i.val)) ≤ B) ∧
    (∀ i : Fin n, bits (u (diagonals a n+i.val)) ≤ B) ∧
    (∀ l ≤ n, bits (u (cutAddress a n l)) ≤ B) ∧
    ∀ i : Fin n, ∀ j : ℕ, ∀ F : Finset (Fin m),
      bits (∑ r ∈ F, (GramCore.run X y n).cols i r * GramRAM.column X y j r) ≤ B := by
  have all := GramInteger.run_bounded (B := w) ind small.1 small.2 n
  refine ⟨fun i j => ?_,fun i => ?_,fun i => ?_,fun l hl => ?_,
    fun i j => all.partialSum i _ (small.col j)⟩
  · rw [h.cache.entries]
    exact all.pairing i _ (small.1 j)
  · rw [h.cache.target]
    exact all.pairing i _ small.2
  · rw [h.cache.diag]
    exact all.pairing i _ (small.1 i)
  · rw [(h.cut hl).2]
    exact (GramInteger.run_bounded (B := w) ind small.1 small.2 l).denom

#print axioms words
#print axioms Materialized.flat
#print axioms Materialized.predecessor
#print axioms scale_at_cut
#print axioms Built.cut
#print axioms Built.frozen
#print axioms Built.determinant
#print axioms Built.bounds
end CVPRelease.CacheRAM
