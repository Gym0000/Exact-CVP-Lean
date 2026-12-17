import ExactCVP.ReleaseAffineGrowth
import ExactCVP.ReleaseShearedLeaf
import ExactCVP.ReleaseShortBits

/-!
# From a reachable reverse draw back to the original coordinates

The bounds are multiplicative on magnitudes and additive on bit widths.
A single level uses its actual diagonal powers, binary shear and chosen row.
-/
namespace CVPRelease.RowGrowth
open CVP CVP.BinaryFiber CVP.CircleKeys CVP.IntegerAveraging
open AffineGrowth CVPBase RationalChart GDD.Sampling

variable {n k d m p w J a h : ℕ} {R : ℚ} (M : Maps (15*d) m)

theorem entry (J : ℕ) (i j : Fin (15*d+m)) :
    |(Shear.T M J i j : ℚ)| ≤ 2 ^ J := by
  have one : (1:ℚ) ≤ 2^J := one_le_pow₀ (by norm_num)
  cases i using Fin.addCases <;> cases j using Fin.addCases
  · rename_i i j
    rw [Shear.T_left_left]
    split
    · rw [Int.cast_pow,Int.cast_ofNat,abs_of_pos (by positivity)]
      exact pow_le_pow_right₀ (by norm_num) (by have := visits_le d J i; omega)
    · simp
  · rename_i i j
    rcases Shear.T_binary M J i j with e|e
    · simp [e]
    · rw [e,Int.cast_one,abs_one]; exact one
  · rw [Shear.T_right_left,Int.cast_zero,abs_zero]
    exact zero_le_one.trans one
  · rw [Shear.T_right_right]
    split
    · simpa using one
    · simp

theorem apply (J : ℕ) {z : Vec (15*d+m)} (hz : Covered z R) :
    Covered (Shear.applyT M J z) (((15*d+m:ℕ):ℚ) * (2^J*R)) := by
  intro i
  rw [Shear.applyT_eq, Matrix.mulVec,dotProduct,Int.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans (b:=∑ _j : Fin (15*d+m), (2:ℚ)^J*R)
  · refine Finset.sum_le_sum fun j _ => ?_
    rw [Int.cast_mul,abs_mul]
    exact mul_le_mul (entry M J i j) (hz j) (abs_nonneg _) (by positivity)
  · simp

theorem size_of_covered {x : Vec n} (hc : Covered x ((2:ℚ)^h)) (i : Fin n) :
    (x i).natAbs.size ≤ h+1 := by
  have b := hc i
  rw [← Int.cast_abs, ← Int.natCast_natAbs] at b
  have l : (x i).natAbs ≤ 2^h := by exact_mod_cast b
  exact (Nat.size_le_size l).trans Nat.size_pow.le

/-- A per-level integer bound without a multiplicative factor on the
width inherited from the source. -/
theorem lifted {z : Vec (15*d+m)} (hz : Covered z ((2:ℚ)^a)) (J : ℕ) :
    Covered (Shear.applyT M J z) ((2:ℚ)^(a+J+(15*d+m))) := by
  intro i
  refine (apply M J hz i).trans ?_
  have hn : ((15*d+m:ℕ):ℚ) ≤ 2^(15*d+m) := by exact_mod_cast (15*d+m).lt_two_pow_self.le
  rw [pow_add,pow_add]
  exact (mul_le_mul_of_nonneg_right hn (by positivity : (0:ℚ) ≤ 2^J*2^a)).trans_eq (by ring)

theorem integer_leaf (A : Spec.Basis n (15*d+m)) (J : ℕ)
    (hk : k ≤ 15*d+m) (t : Fin n → ℚ) (y : Vec (15*d+m-k))
    (hy : Covered y ((2:ℚ)^a))
    (ht : ∀ i : Fin k, |gsCoordinate (levelMatrix A M J) (i.castLE hk) t| ≤ 2^h)
    (hc : ∀ i : Fin k, ∀ j, i.castLE hk < j →
      |gsCoeff (levelMatrix A M J) (i.castLE hk) j| ≤ 2^h)
    (q : Fin k → ℚ) (hq : ∀ i, 0 < q i) (hw : ∀ i, ScalarBounds.ratBits (q i) ≤ w)
    (hp : 1 ≤ p) (hr : ∀ i, (scalarRadius (scalarCeilWidth (q i))
      (scalarBudgetT (1/2^p)) : ℚ) ≤ 2^h)
    (x : Scalar.Tape (IntegerReverse.tapeBits k w p)) :
    let z := IntegerReverse.program w p q (levelCenter A M J hk t y) x
    Covered (Shear.applyT M J (ChartBasis.concat (15*d+m) z y))
      ((2:ℚ)^(a+(15*d+m+2+h)*k+J+(15*d+m))) := by
  intro z
  have hpow (l : ℕ) : (1:ℚ) ≤ 2^l := one_le_pow₀ (by norm_num)
  have before := AffineGrowth.output A M J hk t y (hpow h) (hpow a) hy ht hc q hq hw hp hr x
  apply lifted
  apply concatenate
  · intro i
    refine (before i).trans ?_
    have l : ((15*d+m:ℕ):ℚ)+2 ≤ 2^(15*d+m+2) := by
      exact_mod_cast (15*d+m+2).lt_two_pow_self.le
    rw [pow_add _ a, pow_mul, pow_add _ (15*d+m+2)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right l (by positivity)) _) (by positivity)
  · exact fun i => (hy i).trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right ..))

end CVPRelease.RowGrowth
