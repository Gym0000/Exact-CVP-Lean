module

public import GDD.Lattice.Transference

/-! # The lattice counting hypothesis

Paper form: for each fixed `R₀ ≥ 1` there is a polynomial `p_{R₀}` such that for all dimensions `n`, all full-rank
lattices `L ⊂ ℝⁿ` and `1 ≤ R ≤ R₀`,
`N_L(R) := #{v ∈ L ∖ {0} : ‖v‖ ≤ R·λ₁(L)} ≤ p_{R₀}(n)·2^{κn}·Rⁿ`. -/

@[expose] public section

noncomputable section

namespace GDD.Lattice

variable {n : ℕ}

/-- The set counted by `N_L(R)`: nonzero lattice vectors of length at most `R·λ₁(L)`. -/
def shortVectors (L : Submodule ℤ (E n)) (R : ℝ) : Set (E n) :=
  {v | v ∈ L ∧ v ≠ 0 ∧ ‖v‖ ≤ R * firstMinimum L}

/-- The counting hypothesis `eq:count-hypothesis` with exponent `κ`: for each `R₀ ≥ 1`, one polynomial bound that
holds uniformly over dimensions `n ≥ 1`, full-rank lattices and radii `1 ≤ R ≤ R₀`. -/
def Count (κ : ℝ) : Prop :=
  ∀ R₀ : ℝ, 1 ≤ R₀ → ∃ p : Polynomial ℝ, ∀ n : ℕ, 1 ≤ n → ∀ B : Basis n, ∀ R : ℝ, 1 ≤ R → R ≤ R₀ →
    (shortVectors B.points R).Finite ∧
      ((shortVectors B.points R).ncard : ℝ) ≤ p.eval (n : ℝ) * 2 ^ (κ * n) * R ^ n

end GDD.Lattice
