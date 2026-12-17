import ExactCVP.ReleaseRationalChartShear
import CVP.SmallRankGS

/-!
# Agreement with the rational triangular coordinates

The strict suffix of the flat tuple contains two pieces. Its last block is
the entire representative, and its earlier block is the part of the prefix
already drawn. This gives a second formula using `CVP.SmallRank.later` with
no reduction, adjacency or independence assumption.
-/

namespace CVPRelease.RationalChart

open CVP.BinaryFiber CVPBase
open scoped Matrix

variable {m n d : ℕ} (C : Matrix (Fin m) (Fin n) ℚ)

theorem point_eq_sum (x : Fin n → ℤ) :
    Exact.point C x = ∑ j, x j • C.col j := by
  funext r
  rw [Exact.point_eq, Finset.sum_apply]
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, zsmul_eq_mul, Matrix.col_apply,
    mul_comm (x _ : ℚ)]

theorem later_eq (x : Fin n → ℤ) (i : Fin n) :
    CVP.SmallRank.later C x i =
      (rationalGS C i ⬝ᵥ (∑ j ∈ Finset.Ioi i, x j • C.col j)) / gsLengthSq C i := by
  have hi : Finset.Ioi i = Finset.univ.filter (i < ·) := by ext; simp
  rw [dotProduct_sum, Finset.sum_div, hi, Finset.sum_filter, CVP.SmallRank.later]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i < j
  · rw [ite_eq_left hij, ite_eq_left hij, ← Int.cast_smul_eq_zsmul ℚ, dotProduct_smul,
      smul_eq_mul, mul_div_assoc, gsCoeff, gsCoordinate]
  · rw [ite_eq_right hij, ite_eq_right hij]

variable (hd : d ≤ n) (y : Fin (n-d) → ℤ) (i : Fin d) (z : Fin d → ℤ)

/-- Concatenation puts every coefficient of the supplied lift strictly after
the current index. The first `d` columns are truncated at both ends. -/
theorem later_concat :
    (∑ j ∈ Finset.Ioi (i.castLE hd), ChartBasis.concat n z y j • C.col j) =
      suffixLift C d y + ∑ j ∈ Finset.Ioi i, z j • C.col (j.castLE hd) := by
  let s := Finset.Ioi (i.castLE hd)
  have tail : (∑ j ∈ s, ChartBasis.concat n (0 : Fin d → ℤ) y j • C.col j) =
      suffixLift C d y := by
    change _ = Exact.point C (ChartBasis.concat n (0 : Fin d → ℤ) y)
    rw [point_eq_sum]
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
    have hji : j ≤ i.castLE hd := le_of_not_gt (mt Finset.mem_Ioi.mpr hj)
    rw [ChartBasis.concat_of_lt _ _ j (Nat.lt_of_le_of_lt hji i.isLt), Pi.zero_apply, zero_smul]
  have mid : (∑ j ∈ s, ChartBasis.concat n z 0 j • C.col j) =
      ∑ j ∈ Finset.Ioi i, z j • C.col (j.castLE hd) := by
    let t := s.filter fun j => j.val < d
    have he : (∑ j ∈ t, ChartBasis.concat n z 0 j • C.col j) =
        ∑ j ∈ s, ChartBasis.concat n z 0 j • C.col j := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hj' => ?_
      have hle : d ≤ j.val := le_of_not_gt fun h => hj' (Finset.mem_filter.mpr ⟨hj, h⟩)
      rw [ChartBasis.concat_of_le _ _ j hle, Pi.zero_apply, zero_smul]
    rw [← he]
    symm
    refine Finset.sum_bij (fun j _ => j.castLE hd) ?_ ?_ ?_ ?_
    · intro j hj
      have hlt : i < j := Finset.mem_Ioi.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioi.mpr hlt, j.isLt⟩
    · exact fun _ _ _ _ h => Fin.castLE_injective hd h
    · intro j hj
      obtain ⟨hji, hjd⟩ := Finset.mem_filter.mp hj
      have hlt : i.castLE hd < j := Finset.mem_Ioi.mp hji
      exact ⟨⟨j.val, hjd⟩, Finset.mem_Ioi.mpr hlt, rfl⟩
    · exact fun j _ => by rw [ChartBasis.concat_castLE]
  rw [← ChartBasis.concat_blocks z y]
  simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) tail mid

/-- Rational triangular form of the conditional center for a supplied suffix. -/
theorem center_suffixLift (target : Fin m → ℚ) :
    center C hd target (suffixLift C d y) i z =
      gsCoordinate C (i.castLE hd) target -
        CVP.SmallRank.later C (ChartBasis.concat n z y) (i.castLE hd) := by
  rw [center_eq, later_eq, later_concat, gsCoordinate, ← sub_div,
    dotProduct_add, dotProduct_sub, dotProduct_add]
  ring

/-- The very same formula on the full sheared tuple, with the original suffix order. -/
theorem levelCenter_later {b r k : ℕ} (A : Matrix (Fin m) (Fin (15*b+r)) ℚ)
    (M : Maps (15*b) r) (J : ℕ) (hk : k ≤ 15*b+r)
    (target : Fin m → ℚ) (v : Fin (15*b+r-k) → ℤ) (l : Fin k) (w : Fin k → ℤ) :
    levelCenter A M J hk target v l w =
      gsCoordinate (levelMatrix A M J) (l.castLE hk) target -
        CVP.SmallRank.later (levelMatrix A M J) (ChartBasis.concat (15*b+r) w v) (l.castLE hk) := by
  rw [levelCenter, levelLift_eq, center_suffixLift]

#print axioms point_eq_sum
#print axioms later_eq
#print axioms later_concat
#print axioms center_suffixLift
#print axioms levelCenter_later

end CVPRelease.RationalChart
