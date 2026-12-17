import ExactCVP.ReleaseGreedyReplay

/-!
# From a decoded hit to a final projected minimum

Each cut can be treated separately. Later pivots preserve the quotient
lattice at this cut and size reduction preserves its squared GS length.
No correctness condition is imposed on earlier or later answers.
-/

namespace CVPRelease.Greedy

open Spec (Basis Coeff Shortest)
open CVPBase (columnLattice)
open CVPBase.Distance (squared)
open SVPBoost (Hit)

variable {m n : ℕ} (A : Basis m n) (x : Tapes n) (i : Fin n)

/-- Every batch before `d` contained an actual decoded shortest answer. -/
def Hits (d : ℕ) : Prop := ∀ a : Fin n, a.val < d → Hit (query A x a) (x a)

/-- The factor-one version of the rational projected inequalities. -/
def Optimal (B : Basis m n) : Prop :=
  ∀ a : Fin n, ∀ z : Coeff (n-a.val), z ≠ 0 →
    Projector.squares B a ≤ squared (Projector.image B a.val) 0 z

theorem winner_shortest (h : Hit (query A x i) (x i)) :
    Shortest (query A x i) (winner A x i) := by
  obtain ⟨z, hz, hs⟩ := h
  exact SVPBoost.select_hit _ (SVPBoost.remaining i.isLt) tie hz hs

/-- Normalize the actual winner by its positive gcd. The completed column
in suffix coordinates is exactly the column consumed by the flag step. -/
theorem winner_lift :
    0 < Finset.univ.gcd (winner A x i) ∧
    winner A x i = Finset.univ.gcd (winner A x i) • (changes A x i).col (FlagStep.first i) := by
  have ne : winner A x i ≠ 0 :=
    (SVPBoost.select_spec (query A x i) (SVPBoost.remaining i.isLt) tie (x i)).ne
  exact ⟨Pivot.gcd_pos ne,
    (Pivot.gcd_smul_pivot_col (winner A x i) (SVPBoost.remaining i.isLt)).symm⟩

theorem success_of_hit (h : Hit (query A x i) (x i)) :
    FlagStep.Success (replay A x i.val).basis i (changes A x i) :=
  ⟨changes_unimodular A x i, winner A x i, winner_shortest A x i h,
    _, (winner_lift A x i).1, (winner_lift A x i).2⟩

/-- The actual query and the final projection at this cut generate the same lattice. -/
theorem final_image_lattice :
    columnLattice (Projector.image (replay A x n).basis i.val) = columnLattice (query A x i) := by
  rw [replay_eq_run, query_eq_queryAt]
  exact FlagStep.run_image_lattice A (changes_unimodular A x) i

/-- The selected vector need not be primitive on an error path. The actual
final length always uses its primitive lift. -/
theorem final_score :
    Projector.squares (replay A x n).basis i =
      squared (query A x i) 0 ((changes A x i).col (FlagStep.first i)) := by
  rw [replay_eq_run, query_eq_queryAt]
  exact FlagStep.run_squares A (changes A x) i

/-- Even an isolated correct winner gives the exact final inequality at its
own cut, irrespective of the other tapes. This includes fallback successes. -/
theorem final_minimum (hs : Shortest (query A x i) (winner A x i)) :
    Projector.squares (replay A x n).basis i = squared (query A x i) 0 (winner A x i) ∧
    ∀ z : Coeff (n-i.val), z ≠ 0 → Projector.squares (replay A x n).basis i ≤
      squared (Projector.image (replay A x n).basis i.val) 0 z := by
  obtain ⟨hg, he⟩ := winner_lift A x i
  have score := (final_score A x i).trans (FlagStep.shortest_of_multiple hs hg he).2
  refine ⟨score, ?_⟩
  intro z hz
  obtain ⟨y, hy, e⟩ := FlagStep.nonzero_representative (final_image_lattice A x i) hz
  rw [score, ← FlagStep.squared_eq_of_point_eq e]
  exact hs.2 y hy

theorem optimal_of_hits (h : Hits A x n) : Optimal (replay A x n).basis :=
  fun a => (final_minimum A x a (winner_shortest A x a (h a a.isLt))).2

theorem Optimal.ready {B : Basis m n} (h : Optimal B) (full : LinearIndependent ℚ B.col) :
    Projector.Ready B n := by
  refine ⟨full, ?_, le_rfl⟩
  intro a z hz
  exact (h a z hz).trans (le_mul_of_one_le_left (FlagStep.score_nonneg _ _) (by norm_num))

theorem ready_of_hits (hA : LinearIndependent ℚ A.col) (h : Hits A x n) :
    Projector.Ready (replay A x n).basis n :=
  (optimal_of_hits A x h).ready (replay_represents A x hA n).independent

#print axioms Hits
#print axioms Optimal
#print axioms winner_shortest
#print axioms winner_lift
#print axioms success_of_hit
#print axioms final_image_lattice
#print axioms final_score
#print axioms final_minimum
#print axioms optimal_of_hits
#print axioms Optimal.ready
#print axioms ready_of_hits

end CVPRelease.Greedy
