module

public import GDD.External.SD16.Isolation
public import GDD.External.SD16.PrimitiveCollision

/-! # Sparsification bounds -/

public section

namespace GDD.External.SD16

open GDD.Lattice

variable {n p : ℕ} [Fact p.Prime]

/-- `cdgs:one-direction`, for every fixed-history exact choice of shortest replies. -/
theorem one_direction (B : Basis n) (hn : 1 ≤ n) {r : ℝ}
    (hr : firstMinimum B.points ≤ r) (hp : 101 ≤ p)
    (hlen : r < (p : ℝ) * firstMinimum B.points)
    (hcount : (directionCount B r : ℝ) ≤ (p : ℝ) / (20 * Real.log p))
    (choice : GFH.Residues n p → E n) (hc : ∀ z, IsShortest (kernelLattice B z) (choice z))
    {y : Direction n} (hy : y ∈ directionBall B r) :
    1 / (p : ℝ) - ((directionCount B r : ℝ) - 1) / (p : ℝ) ^ 2 ≤
      uniformProb (directionEvent B r choice hc y) ∧
    uniformProb (directionEvent B r choice hc y) ≤ 1 / (p : ℝ) := by
  classical
  refine one_direction_of_no_collision B ((GFH.firstMinimum_pos B hn).le.trans hr) hlen
    choice hc hy ?_
  intro x hx a he
  obtain ⟨hne, hx⟩ := Finset.mem_erase.mp hx
  have ha : a ≠ 0 := by
    rintro rfl
    exact primitive_reduce_ne_zero x.property.1 (by simpa using he.symm)
  exact (collision B hp hx hy hne ha he.symm).not_ge hcount

/-- `cdgs:hit-probability`. The length-hit probability depends only on the kernel, so this
statement does not need a choice function. -/
theorem hit_probability (B : Basis n) (hn : 1 ≤ n) {r : ℝ}
    (hr : firstMinimum B.points ≤ r) (hp : 101 ≤ p)
    (hlen : r < (p : ℝ) * firstMinimum B.points)
    (hcount : (directionCount B r : ℝ) ≤ (p : ℝ) / (20 * Real.log p)) :
    (directionCount B r : ℝ) / p - (directionCount B r : ℝ) * ((directionCount B r : ℝ) - 1) / (p : ℝ) ^ 2 ≤
      uniformProb (hitEvent B p r) ∧ uniformProb (hitEvent B p r) ≤ (directionCount B r : ℝ) / p := by
  choose choice hc using primeKernelBasis_shortest_exists (p := p) B hn
  exact hit_probability_of_one_direction B ((GFH.firstMinimum_pos B hn).le.trans hr) choice hc
    (fun _ hy => one_direction B hn hr hp hlen hcount choice hc hy)

end GDD.External.SD16
