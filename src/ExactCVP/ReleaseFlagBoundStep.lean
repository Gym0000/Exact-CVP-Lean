import ExactCVP.ReleaseFlagBoundDegree

/-!
# Changes inside one step

The two integer factors of a flag step also have polynomial widths.
First bound the raw update by the entries of the integral pivot.
For the second factor, measure the already bounded reduced columns in
the raw basis. The entire step has a smaller bound using
the preceding reduced basis for the same argument.
-/

namespace CVPRelease.FlagBound

open Spec Spine CVPBase CVPBase.Distance
open FlagStep (Changes run step block update)
open LinftySVP.Algorithm (bits)
open scoped Matrix

variable {m n B w : ℕ} {A : Basis m n} {cs : Changes n}

/-- Any integer coordinates of a stage in a bounded independent basis. -/
theorem Accepted.coordinate_bits (h : Accepted A cs) (ha : ∀ r j, Fits B (A r j)) (k : ℕ)
    {M : Basis m n} {C : Tiny.Change n} (hM : LinearIndependent ℚ M.col)
    (hm : ∀ r j, Fits w (M r j)) (he : (run A cs k).basis = M * C.map (Int.castRingHom ℚ))
    (i j : Fin n) : bits (C i j) ≤ halfWire m n w + radius m n B := by
  have col : latticeMap M (C.col j) = (run A cs k).basis.col j := by rw [he]; rfl
  have score : squared M 0 (C.col j) ≤ ((2 : ℚ) ^ radius m n B) ^ 2 := by
    rw [FlagStep.score_eq_dot, col]
    exact h.column_sq ha k j
  exact (ShortBits.point_size_le M hM (point_norm_le score) i).trans
    (Nat.add_le_add_right (halfWire_le le_rfl hm) _)

/-- This applies in either direction, including the inverse of the
accumulated change and every individual step between consecutive stages. -/
theorem Accepted.between (h : Accepted A cs) (hA : LinearIndependent ℚ A.col)
    (ha : ∀ r j, Fits B (A r j)) (k l : ℕ) {C : Tiny.Change n}
    (he : (run A cs l).basis = (run A cs k).basis * C.map (Int.castRingHom ℚ))
    (r j : Fin n) : 2 * bits (C r j) + 2 ≤ scale m n B ^ 5 := by
  have hc := h.coordinate_bits ha l (h.represents hA k).independent (h.basis_fits ha k) he r j
  have hw := stage_wire_fifth m n B
  unfold wireBits at hw
  omega

theorem Accepted.step_bits (h : Accepted A cs) (hA : LinearIndependent ℚ A.col)
    (ha : ∀ r j, Fits B (A r j)) (i r j : Fin n) :
    2 * bits ((step (run A cs i.val).basis i (cs i)).change r j) + 2 ≤ scale m n B ^ 5 := by
  apply h.between hA ha i.val (i.val + 1) _ r j
  rw [FlagStep.run_basis]
  exact FlagStep.step_coordinates _ _ _

/-- Embedding a suffix change by the identity needs at most one extra
bit if the supplied budget vanishes. -/
theorem block_bits (i : Fin n) (C : Tiny.Change (n - i.val)) (pos : 1 ≤ w)
    (hc : ∀ r j, bits (C r j) ≤ w) (r j : Fin n) : bits (block i C r j) ≤ w := by
  let e : Fin i.val ⊕ Fin (n - i.val) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le i.isLt.le))
  obtain ⟨a, rfl⟩ := e.surjective r
  obtain ⟨b, rfl⟩ := e.surjective j
  change bits ((block i C).submatrix e e a b) ≤ w
  rw [FlagStep.block_split]
  cases a <;> cases b
  · rw [Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
    split
    · exact pos
    · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact hc _ _

theorem Accepted.block_bits (h : Accepted A cs) (hA : LinearIndependent ℚ A.col)
    (ha : ∀ r j, Fits B (A r j)) (i r j : Fin n) :
    bits (block i (cs i) r j) ≤ 2 * coeffBits m n B := by
  apply FlagBound.block_bits i (cs i) _ (h.pivot_bits hA ha i)
  unfold coeffBits halfWire
  omega

/-- A product with an integer matrix adds the two log-magnitudes
and at most the dimension to the entry exponent. -/
theorem mul_entry_abs {u v : ℕ} {C : Tiny.Change n}
    (ha : ∀ r j, |A r j| ≤ (2 : ℚ) ^ u) (hc : ∀ i j, bits (C i j) ≤ v)
    (r : Fin m) (j : Fin n) :
    |(A * C.map (Int.castRingHom ℚ)) r j| ≤ (2 : ℚ) ^ (n + (u + v)) := by
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin n, (2 : ℚ) ^ (u + v) := by
      apply Finset.sum_le_sum
      intro i _
      change |A r i * (C i j : ℚ)| ≤ _
      rw [abs_mul, pow_add]
      apply mul_le_mul (ha r i) _ (abs_nonneg _) (by positivity)
      rw [← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast (Nat.size_le.mp (hc i j)).le
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_add _ n (u + v)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le)
        (by positivity)

/-- Field width of the unprojected pivot output before size reduction. -/
def updateBits (m n B : ℕ) : ℕ := basisBits m n B + n + 2 * coeffBits m n B

/-- Coordinates from the original input through the raw pivot. -/
theorem raw_coordinates (A : Basis m n) (cs : Changes n) (i : Fin n) :
    update (run A cs i.val).basis i (cs i) =
      A * ((run A cs i.val).change * block i (cs i)).map (Int.castRingHom ℚ) := by
  rw [FlagStep.update_coordinates, FlagStep.run_coordinates A cs i.val,
    Matrix.map_mul, Matrix.mul_assoc]

theorem Accepted.update_fits (h : Accepted A cs) (hA : LinearIndependent ℚ A.col)
    (ha : ∀ r j, Fits B (A r j)) (i : Fin n) (r : Fin m) (j : Fin n) :
    Fits (updateBits m n B) (update (run A cs i.val).basis i (cs i) r j) := by
  have hd : (update (run A cs i.val).basis i (cs i)).den ∣ denominator A 0 := by
    rw [raw_coordinates]
    exact mul_den_dvd _ (entry_dvd A 0)
  have hd' := Nat.le_of_dvd (denominator_pos A 0) (Matrix.den_dvd_iff.mp hd r j)
  have bound : |update (run A cs i.val).basis i (cs i) r j| ≤
      (2 : ℚ) ^ (n + (radius m n B + 2 * coeffBits m n B)) := by
    rw [FlagStep.update_coordinates]
    exact mul_entry_abs (h.entry_abs ha _) (h.block_bits hA ha i) r j
  rw [show updateBits m n B =
      n * (m * B) + (n + (radius m n B + 2 * coeffBits m n B)) + 1 by
    unfold updateBits basisBits
    omega]
  exact fits_of_abs_den bound (hd'.trans (denominator_le ha))

theorem update_eighth (m n B : ℕ) : updateBits m n B + 2 ≤ 2 * scale m n B ^ 8 := by
  have base : basisBits m n B + n ≤ scale m n B ^ 3 := by
    unfold basisBits radius scale
    ring_nf
    omega
  have he := base.trans (Nat.pow_le_pow_right (scale_pos m n B) (by decide : 3 ≤ 8))
  have hw := coeff_eighth m n B
  unfold updateBits
  omega

/-- Every word of the descending size-reduction change itself. -/
theorem Accepted.pass_bits (h : Accepted A cs) (hA : LinearIndependent ℚ A.col)
    (ha : ∀ r j, Fits B (A r j)) (i r j : Fin n) :
    let U := update (run A cs i.val).basis i (cs i)
    2 * bits ((lllReducePass U).2 r j) + 2 ≤ 2 * scale m n B ^ 10 := by
  intro U
  have hu : LinearIndependent ℚ U.col :=
    FlagStep.update_independent _ i _ (h.represents hA _).independent (h.det i)
  have he : (run A cs (i.val + 1)).basis = U * (lllReducePass U).2.map (Int.castRingHom ℚ) := by
    rw [FlagStep.run_basis, FlagStep.step_basis, ← lllReducePass_change, lllReducePass_basis]
  have hc := h.coordinate_bits ha _ hu (h.update_fits hA ha i) he r j
  have hw := (wire_power m n B (updateBits m n B)).trans
    (Nat.mul_le_mul_left _ (update_eighth m n B))
  rw [Nat.mul_left_comm (scale m n B ^ 2) 2, ← pow_add, show 2 + 8 = (10 : ℕ) by decide] at hw
  unfold wireBits at hw
  omega

#print axioms updateBits

end CVPRelease.FlagBound
