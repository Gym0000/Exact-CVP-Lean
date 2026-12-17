import ExactCVP.ReleaseShortBitsDet

/-!
# From rational field widths to wire bounds

The signed integer encoder doubles each magnitude width. Half of the
input length therefore pays for the determinant estimate, including
the permutation count since a full-column matrix has at least n² entries.
-/

namespace CVPRelease.ShortBits

open Spec CVP.FixedMoves CVPBase.Distance

variable {m n u : ℕ} (A : Basis m n)

/-- Separate the header, the two kinds of payload and the fixed field overhead. -/
theorem svp_length_eq :
    (svpBits A).length = 2 * (m.size + n.size) + 4 +
      (2 * (numBits A + denBits A) + 4 * (m * n)) := by
  rw [Wire.svpBits_length, Finset.sum_comm]
  simp only [Wire.fractionLength_eq, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    numBits_eq, colBits_eq, denBits_eq]
  ring

theorem rank_le_rows (hA : LinearIndependent ℚ A.col) : n ≤ m := by
  simpa only [Module.finrank_pi, Fintype.card_fin] using hA.fintype_card_le_finrank

/-- There is room for one extra bit when passing from a weak magnitude
bound to a strict power of two. -/
theorem basisExponent_succ_le (hA : LinearIndependent ℚ A.col) :
    basisExponent A + 1 ≤ (svpBits A).length / 2 := by
  have := Nat.mul_le_mul_right n (rank_le_rows A hA)
  rw [basisExponent, svp_length_eq]
  omega

/-- A full-column basis pays for all the coefficient fields, even when
one or both index types are empty. -/
theorem rank_cost (hA : LinearIndependent ℚ A.col) :
    4 * n + 4 ≤ (svpBits A).length := by
  have hn : n ≤ m * n := by
    by_cases h : n = 0
    · simp [h]
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right n
      (show 1 ≤ m from (Nat.pos_of_ne_zero h).trans_le (rank_le_rows A hA))
  rw [svp_length_eq]
  omega

/-- Euclidean norm control implies the coordinatewise rational bound
needed in the square subsystem. -/
theorem image_abs_le {z : Coeff n} {R : ℚ} (hz : ‖point A z‖ ≤ (R : ℝ)) (i : Fin m) :
    |A.mulVec (fun j => (z j : ℚ)) i| ≤ R := by
  have h := (PiLp.norm_apply_le (point A z) i).trans hz
  rw [Real.norm_eq_abs] at h
  change |((A.mulVec (fun j => (z j : ℚ)) i : ℚ) : ℝ)| ≤ _ at h
  exact_mod_cast h

/-- Signed exponents allow radii below one. Truncating the final bit
budget at zero also handles a ball containing just the origin. -/
theorem point_size_le_zpow (hA : LinearIndependent ℚ A.col) {z : Coeff n} {v : ℤ}
    (hz : ‖point A z‖ ≤ (2 : ℝ) ^ v) (j : Fin n) :
    (z j).natAbs.size ≤ (↑((svpBits A).length / 2) + v : ℤ).toNat := by
  have hr : ‖point A z‖ ≤ (((2 : ℚ) ^ v : ℚ) : ℝ) := by
    rw [Rat.cast_zpow, Rat.cast_ofNat]
    exact hz
  have h := solution_abs_le_scaled A hA _ (by positivity) (image_abs_le A hr) j
  rw [← Int.cast_abs, ← Int.natCast_natAbs, ← zpow_natCast, ← zpow_add₀ (by norm_num)] at h
  let b := (↑((svpBits A).length / 2) + v : ℤ).toNat
  have he : (basisExponent A : ℤ) + v < (b : ℤ) := by
    have := basisExponent_succ_le A hA
    unfold b
    omega
  have ht := h.trans_lt (zpow_lt_zpow_right₀ (by norm_num) he)
  rw [zpow_natCast] at ht
  apply Nat.size_le.mpr
  exact_mod_cast ht

/-- Every point in a dyadic ball has small coefficients. The estimate
includes zero and needs no hypothesis on the coefficient tuple itself. -/
theorem point_size_le (hA : LinearIndependent ℚ A.col) {z : Coeff n}
    (hz : ‖point A z‖ ≤ (2 : ℝ) ^ u) (j : Fin n) :
    (z j).natAbs.size ≤ (svpBits A).length / 2 + u := by
  have h : ‖point A z‖ ≤ (2 : ℝ) ^ (u : ℤ) := by rwa [zpow_natCast]
  simpa only [← Int.natCast_add, Int.toNat_natCast] using point_size_le_zpow A hA h j

/-- Magnitude form of the dyadic ball estimate, with a strict cutoff. -/
theorem point_abs_lt (hA : LinearIndependent ℚ A.col) {z : Coeff n}
    (hz : ‖point A z‖ ≤ (2 : ℝ) ^ u) (j : Fin n) :
    (z j).natAbs < 2 ^ ((svpBits A).length / 2 + u) :=
  Nat.size_le.mp (point_size_le A hA hz j)

/-- A bound relative to a chosen column avoids counting its numerator
bits twice. The extra bit covers equality at an exact power of two. -/
theorem point_size_le_column (hA : LinearIndependent ℚ A.col) {z : Coeff n} (j : Fin n)
    (hz : ‖point A z‖ ≤ (2 : ℝ) ^ (colBits A j + u)) :
    (z j).natAbs.size ≤ basisExponent A + u + 1 := by
  have hr : ‖point A z‖ ≤ (((2 : ℚ) ^ (colBits A j + u) : ℚ) : ℝ) := by
    push_cast
    exact hz
  have h := solution_abs_le_column A hA _ j (image_abs_le A hr)
  rw [← Int.cast_abs, ← Int.natCast_natAbs] at h
  have ha : (z j).natAbs ≤ 2 ^ (basisExponent A + u) := by exact_mod_cast h
  exact Nat.size_le.mpr (ha.trans_lt (pow_lt_pow_right₀ (by decide) (Nat.lt_succ_self _)))

/-- A directly computable polynomial with degree two and leading coefficient one. -/
def cap (l : ℕ) : ℕ := l * l

theorem cap_eq (l : ℕ) : cap l = l ^ 2 := (sq l).symm

/-- Sum per-field budgets and add the single success bit. -/
theorem answer_length_of_fields {z : Coeff n} {l : ℕ}
    (hb : ∀ j, 2 * (z j).natAbs.size + 2 ≤ l) :
    (answer z).length ≤ n * l + 1 := by
  rw [Wire.answer_length]
  apply Nat.add_le_add_right
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (f := fun j => 2 * (z j).natAbs.size + 2)
      (g := fun _ => l) (fun j _ => hb j)

/-- Cost of a tagged tuple, including the sign and delimiter of each field. -/
theorem answer_length_of_size {z : Coeff n} {b : ℕ}
    (hb : ∀ j, (z j).natAbs.size ≤ b) :
    (answer z).length ≤ n * (2 * b + 2) + 1 :=
  answer_length_of_fields fun j => Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hb j)) 2

/-- Convert the rank-dependent estimate to a bound in the input length alone. -/
theorem rank_length_le_cap {l : ℕ} (hn : 4 * n + 4 ≤ l) : n * l + 1 ≤ cap l := by
  unfold cap
  nlinarith [Nat.mul_le_mul_right l hn]

/-- If the rank and per-field width both fit, the entire tuple fits the cap. -/
theorem answer_length_le_cap {z : Coeff n} {l : ℕ}
    (hn : 4 * n + 4 ≤ l) (hb : ∀ j, (z j).natAbs.size ≤ l) :
    (answer z).length ≤ cap l := by
  refine (answer_length_of_size hb).trans ?_
  unfold cap
  nlinarith [Nat.mul_le_mul_right l hn]

/-- A uniform reply bound for a given norm budget, with no optimality premise. -/
theorem point_answer_length (hA : LinearIndependent ℚ A.col) {z : Coeff n}
    (hz : ‖point A z‖ ≤ (2 : ℝ) ^ u) :
    (answer z).length ≤ cap ((svpBits A).length + u) := by
  apply answer_length_le_cap ((rank_cost A hA).trans (Nat.le_add_right _ _))
  intro j
  exact (point_size_le A hA hz j).trans (Nat.add_le_add_right (Nat.div_le_self _ _) u)

end CVPRelease.ShortBits
