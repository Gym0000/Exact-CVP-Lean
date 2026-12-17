import ExactCVP.ReleaseLevelBitsBounds

/-!
# Endpoint cuts, reduced fractions and a nonzero binary lift
-/

namespace CVPRelease.LevelBits

open CVP.BinaryFiber CVPBase RationalChart Spine
open ScalarBounds (ratBits)
open scoped Matrix

variable {p d m W V s : ℕ}

/-- The empty prefix needs no positivity or rank premise. It reads an
empty tape for either implementation, including on empty input. -/
theorem empty_cut (B : Spec.Basis p (15*d+m)) (M : Maps (15*d) m) (J : ℕ)
    (t : Fin p → ℚ) (Q : ℚ) (y : Fin (15*d+m-0) → ℤ) (s : ℕ) :
    let hk := Nat.zero_le (15*d+m)
    let w := RationalReader.width B hk J Q
    let q := levelWidthSq B M J hk Q
    let c := levelCenter B M J hk t y
    w = 0 ∧ Reverse.tapeBits 0 w s = 0 ∧
      ∀ x, IntegerReverse.program w s q c x = 0 ∧ Reverse.program w s q c x = 0 := by
  intro hk w q c
  exact ⟨rfl, Nat.zero_mul _, fun _ => ⟨Subsingleton.elim .., Subsingleton.elim ..⟩⟩

/-- The full prefix has a zero-bit incoming suffix, with no extra bit
even at rank zero. The field budget is unchanged. -/
theorem full_cut {B : Spec.Basis p (15*d+m)} {t : Fin p → ℚ} {Q : ℚ}
    (hB : LinearIndependent ℚ B.col) (hb : ∀ r j, Fits W (B r j))
    (ht : ∀ r, Fits W (t r)) (hQ : 0 < Q) (hV : Fits V Q)
    (M : Maps (15*d) m) (J : ℕ) (y : Fin (15*d+m-(15*d+m)) → ℤ) (hs : 1 ≤ s) :
    suffixWidth y = 0 ∧ Bounds B M J le_rfl t Q y W V 0 s := by
  have hy (j : Fin (15*d+m-(15*d+m))) : (y j).natAbs.size ≤ 0 := by
    have hj := j.isLt
    omega
  exact ⟨Nat.eq_zero_of_le_zero (suffixWidth_le_iff.mpr hy),
    level_bounds hB hb ht hQ hV M J le_rfl hy hs⟩

/-- The full certificate with zero rows, zero columns, and zero input
and suffix widths. Only the positive variance has a nonempty field. -/
theorem empty_input (B : Spec.Basis 0 (15*0+0)) (t : Fin 0 → ℚ)
    (M : Maps (15*0) 0) (J : ℕ) (y : Fin 0 → ℤ) :
    Bounds B M J le_rfl t 1 y 0 1 0 1 := by
  have hB : LinearIndependent ℚ B.col := by
    rw [linearIndependent_iff_gsLengthSq_pos]
    exact fun i => Fin.elim0 i
  exact level_bounds hB (fun r => Fin.elim0 r) (fun r => Fin.elim0 r)
    zero_lt_one (by unfold Fits; decide) M J le_rfl (fun j => Fin.elim0 j) le_rfl

section Rectangular

-- Columns (1/2, 1, 0) and (1, 0, 1/2). The target is outside their span.
private def rect : Spec.Basis 3 (15*0+2) := fun r j =>
  match r.val, j.val with
  | 0, 0 | 2, 1 => ⟨1, 2, by decide, by decide⟩
  | 0, 1 | 1, 0 => Exact.integer 1
  | _, _ => Exact.zero

private def target (r : Fin 3) : ℚ :=
  match r.val with
  | 0 => ⟨1, 3, by decide, by decide⟩
  | 1 => ⟨-1, 4, by decide, by decide⟩
  | _ => Exact.zero

private def variance : ℚ := ⟨5, 6, by decide, by decide⟩

private theorem rect_rank : LinearIndependent ℚ rect.col := by
  rw [linearIndependent_iff_gsLengthSq_pos]
  intro i
  rw [← Exact.lengthSq_eq]
  fin_cases i <;> decide

private theorem coordinate_eq {n : ℕ} (C : Spec.Basis p n) (i : Fin n) (u : Fin p → ℚ) :
    gsCoordinate C i u = Exact.div (Exact.dot (Exact.gs C i) u) (Exact.lengthSq C i) := by
  rw [Exact.div_eq, Exact.dot_eq, Exact.gs_eq, Exact.lengthSq_eq]
  rfl

/-- The second coordinate has a six-bit denominator. The strictly
earlier coefficient vanishes and the later one is a proper fraction. -/
theorem rectangular_fields :
    let M := RationalReader.blanks 0 2
    let C := levelMatrix rect M 0
    let q := levelWidthSq rect M 0 le_rfl variance
    gsCoordinate C 0 target = ⟨-1, 15, by decide, by decide⟩ ∧
    gsCoordinate C 1 target = ⟨22, 63, by decide, by decide⟩ ∧
    gsCoeff C 0 1 = ⟨2, 5, by decide, by decide⟩ ∧ gsCoeff C 1 0 = 0 ∧
    q 0 = ⟨2, 3, by decide, by decide⟩ ∧ q 1 = ⟨50, 63, by decide, by decide⟩ ∧
    RationalReader.width rect le_rfl 0 variance = 6 := by
  simp only [gsCoeff, coordinate_eq]
  decide

/-- At the interior cut the actual reservation has two bits. The signed
suffix makes the center larger than this reservation. Both readers are
certified at the smaller width and minimum positive precision. -/
theorem strict_reservation :
    let M := RationalReader.blanks 0 2
    let hk : 1 ≤ 15*0+2 := by decide
    let y : Fin (15*0+2-1) → ℤ := fun _ => -3
    let w := RationalReader.width rect hk 0 variance
    let c := levelCenter rect M 0 hk target y
    w = 2 ∧ w < H 3 2 3 3 0 ∧ c 0 0 = ⟨17, 15, by decide, by decide⟩ ∧
      w < ratBits (c 0 0) ∧ Bounds rect M 0 hk target variance y 3 3 2 1 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  let M := RationalReader.blanks 0 2
  let hk : 1 ≤ 15*0+2 := by decide
  let y : Fin (15*0+2-1) → ℤ := fun _ => -3
  have hw : inputWidth rect target = 3 := by decide
  have hv : ratBits variance = 3 := by decide
  have hy : suffixWidth y = 2 := by decide +revert
  have h := from_input rect_rank (by decide : 0 < variance) M 0 hk target y (le_refl 1)
  rw [hw, hv, hy] at h
  exact h

end Rectangular

section Binary

private def ones : Maps (15*1) 1 := fun _ _ => (⟨1, Nat.lt_succ_self 1⟩ : Fin 2)

-- At the first column the projection is the identity.
private theorem unit_first :
    rationalGS (1 : Spec.Basis (15*1+1) (15*1+1)) 0 = Pi.single 0 1 := by
  rw [ProjectionBits.rationalGS_eq_projectOff, Fin.val_zero, projectOff_zero]
  funext r
  simp only [Matrix.col_apply, Matrix.one_apply, Pi.single_apply]

private theorem unit_length :
    gsLengthSq (1 : Spec.Basis (15*1+1) (15*1+1)) 0 = 1 := by
  rw [gsLengthSq, unit_first, single_one_dotProduct, Pi.single_eq_same]

/-- A genuine binary shear at positive depth. Changing the key changes a
coefficient from zero to one half while the first squared width stays
at five quarters. This cut lies inside the upper block. -/
theorem binary_shear :
    let B : Spec.Basis (15*1+1) (15*1+1) := 1
    let M := RationalReader.blanks 1 1
    let hk : 1 ≤ 15*1+1 := by decide
    gsCoeff (levelMatrix B M 1) 0 15 = 0 ∧
      gsCoeff (levelMatrix B ones 1) 0 15 = 1 / 2 ∧
      levelWidthSq B ones 1 hk 5 0 = 5 / 4 ∧
      RationalReader.width B hk 1 5 = 3 ∧ widthBits (levelMatrix B ones 1) hk 5 = 3 := by
  intro B M hk
  have diag (K : Maps (15*1) 1) : Shear.T K 1 0 0 = 2 := by
    rw [Shear.T_diag]
    decide
  have coeff (K : Maps (15*1) 1) :
      gsCoeff (levelMatrix B K 1) 0 15 = (Shear.T K 1 0 15 : ℚ) / 2 := by
    rw [gsCoeff, gsCoordinate, level_rationalGS, level_gsLengthSq, diag]
    unfold B
    rw [unit_first, unit_length, smul_dotProduct, single_one_dotProduct, smul_eq_mul,
      Matrix.col_apply, levelMatrix_eq, Matrix.one_mul]
    change (2 : ℤ) * (Shear.T K 1 0 15 : ℚ) / (((2 : ℤ) : ℚ)^2 * 1) = _
    norm_num
    ring
  have hq (K : Maps (15*1) 1) : levelWidthSq B K 1 hk 5 0 = 5 / 4 := by
    rw [levelWidthSq_eq]
    change (5 : ℚ) / ((Shear.T K 1 0 0 : ℚ)^2 * gsLengthSq B 0) = _
    rw [diag, unit_length]
    norm_num
  have hw : RationalReader.width B hk 1 5 = 3 := by
    change max (ratBits (levelWidthSq B M 1 hk 5 0)) 0 = 3
    rw [hq, ← Exact.div_eq]
    decide
  refine ⟨?_, ?_, hq ones, hw, (width_eq B ones 1 hk 5).symm.trans hw⟩
  · rw [coeff, show Shear.T M 1 0 15 = 0 by decide +revert]
    norm_num
  · rw [coeff, show Shear.T ones 1 0 15 = 1 by decide]
    norm_num

private theorem first_lift (u : ℤ) :
    levelLift (1 : Spec.Basis (15*1+1) (15*1+1)) ones 0 1 (fun _ => u) 0 = (u : ℚ) := by
  rw [levelLift, Exact.point_eq, Matrix.one_mulVec, Shear.applyT_eq]
  let z := ChartBasis.concat (15*1+1) (fun _ : Fin 1 => (0 : ℤ)) (fun _ => u)
  change (((Shear.T ones 0 *ᵥ z) ((0 : Fin (15*1)).castAdd 1) : ℤ) : ℚ) = _
  rw [Shear.mulVec_left, Fin.sum_univ_one]
  change (((2 : ℤ) ^ _ * 0 + 1 * u : ℤ) : ℚ) = _
  rw [mul_zero, zero_add, one_mul]

/-- At depth zero the binary column still contributes the old suffix.
All attempts on the all-ones tape fail. The emitted integer has exactly
the incoming magnitude width, which the center also needs. -/
theorem suffix_attained (u : ℤ) (hs : 1 ≤ s) :
    let B : Spec.Basis (15*1+1) (15*1+1) := 1
    let hk : 1 ≤ 15*1+1 := by decide
    let y : Fin (15*1+1-1) → ℤ := fun _ => u
    let w := RationalReader.width B hk 0 1
    let q := levelWidthSq B ones 0 hk 1
    let c := levelCenter B ones 0 hk 0 y
    let x : Scalar.Tape (Reverse.tapeBits 1 w s) := fun _ => true
    let z := Reverse.program w s q c x
    let a := c 0 (Reverse.before 0 z)
    w = 1 ∧ Reverse.trials s (q 0) a (Scalar.chunk (w := ScalarBounds.tapeBound w s) x 0) =
      ScalarBounds.attempts s ∧ z 0 = -u ∧ (z 0).natAbs.size = u.natAbs.size ∧
      u.natAbs.size ≤ ratBits a ∧ ratBits a ≤ u.natAbs.size + growth 16 16 1 1 0 s := by
  intro B hk y w q c x z a
  have hB : LinearIndependent ℚ B.col := by
    have he : B.col = fun i => Pi.single i (1 : ℚ) := by
      funext i r
      simp only [B, Matrix.col_apply, Matrix.one_apply, Pi.single_apply]
    rw [he]
    exact Pi.linearIndependent_single_one _ _
  have hb (i j) : Fits 1 (B i j) := by
    rw [show B = 1 from rfl, Matrix.one_apply]
    split <;> unfold Fits <;> decide
  have ht (r : Fin (15*1+1)) : Fits 1 ((0 : Fin (15*1+1) → ℚ) r) := by
    rw [Pi.zero_apply]
    unfold Fits
    decide
  have h := level_bounds hB hb ht (zero_lt_one : (0 : ℚ) < 1) (V := 1)
    (by unfold Fits; decide) ones 0 hk (y := y) (Y := u.natAbs.size) (fun _ => le_rfl) hs
  have diag (K : Maps (15*1) 1) : Shear.T K 0 0 0 = 1 := by
    rw [Shear.T_diag]
    decide
  have hw : w = 1 := by
    change max (ratBits (levelWidthSq B (RationalReader.blanks 1 1) 0 hk 1 0)) 0 = 1
    rw [levelWidthSq_eq]
    change max (ratBits (1 / ((Shear.T (RationalReader.blanks 1 1) 0 0 0 : ℚ)^2 *
      gsLengthSq B 0))) 0 = 1
    rw [diag, unit_length, Int.cast_one, one_pow, one_mul, div_one]
    decide
  have ha : a = ((-u : ℤ) : ℚ) := by
    change levelCenter B ones 0 hk 0 y 0 (Reverse.before 0 z) = _
    rw [levelCenter, center_eq, level_rationalGS, level_gsLengthSq]
    have he : (0 : Fin 1).castLE hk = 0 := rfl
    rw [he, diag, unit_first, unit_length, Int.cast_one, one_smul, single_one_dotProduct]
    have hnone : Finset.Ioi (0 : Fin 1) = ∅ := by ext i; simp
    rw [hnone, Finset.sum_empty, add_zero, sub_zero, first_lift, one_pow, mul_one,
      div_one, Int.cast_neg]
  have trial := Reverse.integer_ones (h.fields.positive 0) (h.reservation 0) hs (-u)
  have hz : z 0 = -u := by
    refine (Reverse.program_apply w s q c x 0).trans ?_
    change Reverse.draw s (q 0) a _ = _
    rw [ha]
    exact trial.2
  refine ⟨hw, ?_, hz, by rw [hz, Int.natAbs_neg], ?_, (h.draw x).2.polynomial.2.1 0⟩
  · rw [ha]
    exact trial.1
  · rw [ha]
    have hn := (ScalarBounds.ratBits_le.mp (le_refl (ratBits ((-u : ℤ) : ℚ)))).1
    rwa [Rat.num_intCast, Int.natAbs_neg] at hn

end Binary

-- The small rational inputs and key are executable as well.
#print axioms rect
#print axioms target
#print axioms variance
#print axioms ones

end CVPRelease.LevelBits
