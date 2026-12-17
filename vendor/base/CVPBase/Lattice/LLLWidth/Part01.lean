/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Lattice.LLLFuel

/-!
# A bound on the common denominator of the LLL input

The common denominator divides the product of the entry denominators.
If either dimension is zero, the product is one.
-/

@[expose] public section

namespace CVPBase

/-- A bit bound on each entry denominator bounds the common denominator of the matrix. -/
theorem matrix_den_le_pow_of_size {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : ℕ)
    (hden : ∀ i j, (A i j).den.size ≤ b) : A.den ≤ 2 ^ (b * (m * n)) := by
  let P := ∏ p : Fin m × Fin n, (A p.1 p.2).den
  have hdvd : A.den ∣ P := by
    rw [Matrix.den]
    exact Finset.lcm_dvd fun p hp => Finset.dvd_prod_of_mem _ hp
  have hpos : 0 < P := Finset.prod_pos fun p _ => (A p.1 p.2).den_pos
  calc
    A.den ≤ P := Nat.le_of_dvd hpos hdvd
    _ ≤ ∏ _p : Fin m × Fin n, 2 ^ b := by
      apply Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
      intro p _
      exact (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (hden p.1 p.2))
    _ = _ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin, ← pow_mul]

end CVPBase
