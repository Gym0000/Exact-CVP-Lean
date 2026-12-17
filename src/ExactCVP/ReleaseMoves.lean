import ExactCVP.ReleaseWeakBall
import ExactCVP.ReleaseCoverProb
import ExactCVP.ReleaseGrid
import ExactCVP.ReleaseMovesGrid

/-!
# Finite-residue movement nets

* `net_law` gives the exact experiment, support invariants and coverage probability.
* `sample_failure` retains two extra bits for combining events.
* `sample_take` and `shared_prefixes` give the marginal and joint laws of short
  and long tables. `prefix_scan_bound` accounts for the prefix of a stored
  table and `correction_scan_bound` for processing a prefix of the raw stream.
* `coupled_grid` works with arbitrary dependence between tables. `prefix_grid`
  uses one stream for the whole finite family.
* `cold_hot_grid` instantiates the two budgets and the dyadic cutoff on the
  actual rational matrix grid. Only its proof selects the useful positions.
-/

namespace CVPRelease.Moves

open CVP CVP.FixedMoves CVP.ListCard CVP.GaussianMass CVP.Parameters
open GDD.Prob

variable {m n d u : ℕ} (A : Spec.Basis m n) {S : FasterSVP.RAM.Program} {ρ : ℝ}
    (hS : Spec.ExactSVP S ρ) (hA : LinearIndependent ℚ A.col)

include hA in
/-- Complete movement net law for an explicit IID list of integer coefficients.
The bound on the length and every point's norm holds on the entire support.
The distinguished zero in `Covered` costs no additional draw. -/
theorem net_law {q : ℚ} (hq : 0 < q) (hd : 1 ≤ d) (hn : 132*d ≤ n)
    (hg : logRatio (groupOf A) (Real.sqrt (q:ℝ)) ≤ 17*d)
    (room : 4*n*Real.sqrt (q:ℝ) ≤ (2:ℝ)^u) (k : ℕ) :
    let H := Weak.height A u
    let R := Weak.tax H * 2^(132*d+1) * (H+k+2)
    let μ := (iidList (Weak.draw A S (Rect.cost hS) H) R).map (keep A u)
    (∀ xs ∈ μ.support, xs.length = R ∧ ∀ c ∈ xs, ‖point A c‖ ≤ (2:ℝ)^u) ∧
    1 - (2:ℝ)^(-(k:ℝ)) ≤ eventProb μ {xs | NetDepth.Covered A d q xs} := by
  intro H R μ
  have same : μ = sample A hS u d k := (sample_eq A hS u d k).symm
  rw [same]
  constructor
  · intro xs hx
    have ok := sample_support A hS hx
    rw [repetitions_eq] at ok
    exact ok
  · rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← one_div]
    exact sample_covered A hS hA hq hd hn hg room k

/-- Increasing the rank budget strictly increases the number of entries. -/
theorem repetitions_strict (H k : ℕ) {a b : ℕ} (h : a < b) :
    repetitions H a k < repetitions H b k := by
  rw [repetitions_eq, repetitions_eq]
  apply Nat.mul_lt_mul_of_pos_right _ (by omega)
  apply Nat.mul_lt_mul_of_pos_left _ (Weak.tax_pos H)
  exact pow_lt_pow_right₀ (by decide) (by omega)

/-- The scheduled cold table is a proper prefix of the hot table.
Preprocessing uses exactly the hot budget. -/
theorem cold_hot_lengths {c : Schedule} (large : Large c n) {k : ℕ}
    {xs : List (Spec.Coeff n)} (hx : xs ∈ (sample A hS u (hot c n) k).support) :
    let H := Weak.height A u
    let R := repetitions H (cold c n) k
    (xs.take R).length = R ∧ R < xs.length ∧
      xs.length = repetitions H (hot c n) k ∧ ∀ v ∈ xs, ‖point A v‖ ≤ (2:ℝ)^u := by
  intro H R
  have sep := large.grid.1
  have lt : cold c n < hot c n := by omega
  have long := sample_support A hS hx
  have short := prefix_support A hS lt.le hx
  exact ⟨short.1, (repetitions_strict H k lt).trans_eq long.1.symm, long⟩

include hA in
/-- One public radius and one long sample suffice for the two strictly
ordered grid witnesses. The cold correction reads just its own prefix. -/
theorem cold_hot_grid {c : Schedule} {δ : ℝ} (hc : Fits c ρ δ)
    (hn : cutoff c ≤ n) (k : ℕ) :
    let G := Grid.squares (Grid.matrixGrid A)
    let U := gridExponent A
    let H := Weak.height A U
    ∃ (i j : Fin G.length) (x y : ℚ), i < j ∧
      x = (G[i].1:ℚ) / G[i].2 ∧ y = (G[j].1:ℚ) / G[j].2 ∧ 0 < x ∧ x < y ∧
      Grid.Admissible (groupOf A) (cold c n) (Real.sqrt (x:ℝ)) ∧
      Grid.Admissible (groupOf A) (hot c n) (Real.sqrt (y:ℝ)) ∧
      1 - 1 / (2:ℝ)^k ≤ eventProb (sample A hS U (hot c n) k)
        {xs | NetDepth.Covered A (cold c n) x (xs.take (repetitions H (cold c n) k)) ∧
          NetDepth.Covered A (hot c n) y xs} := by
  intro G U H
  have large := hc.large hn
  have sep := large.grid.1
  have rank := large.width
  obtain ⟨i, j, x, y, ij, ex, ey, hx, xy, gx, gy⟩ := Grid.cold_hot_squared A hA hc hn
  have strict : logRatio (groupOf A) (Real.sqrt (x:ℝ)) <
      logRatio (groupOf A) (Real.sqrt (y:ℝ)) :=
    gx.2.2.trans_lt ((show 17*(cold c n:ℝ) < 16*(hot c n:ℝ) by
      exact_mod_cast sep).trans_le gy.2.1)
  have lt : x < y := xy.lt_of_ne fun e => strict.ne (by rw [e])
  have idx : i < j := ij.lt_of_ne fun e => lt.ne (ex.trans (by rw [e, ey]))
  have room (a : Fin G.length) :
      4*n*Real.sqrt (((G[a].1:ℚ) / G[a].2 : ℚ):ℝ) ≤ (2:ℝ)^U :=
    grid_room A (List.getElem_mem a.isLt)
  refine ⟨i, j, x, y, idx, ex, ey, hx, lt, gx, gy, ?_⟩
  exact shared_prefixes A hS hA hx (hx.trans lt) large.cold_pos (by omega) (by omega)
    gx.2.2 gy.2.2 (by rw [ex]; exact room i) (by rw [ey]; exact room j) k

end CVPRelease.Moves
