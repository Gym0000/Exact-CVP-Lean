import ExactCVP.ReleaseMixedRadixScore

/-!
# Charging the changed presentation to the original wire

At each cut at least one original column has nonzero projection. Exact
minimality therefore bounds the new Gram–Schmidt vector by an input column.
Size reduction bounds the entire new column. The original denominator and
a rectangular Cramer estimate pay for its two rational fields and the
entries of the integer transformation, independently of the transcript.
-/

namespace CVPRelease.MixedRadix

open Spec CVPBase CVPBase.Distance
open ShortBits (numBits denBits basisExponent)
open Spine (Fits)
open scoped Matrix

variable {m n : ℕ} {A B : Basis m n} {U : Tiny.Change n}

theorem projected_column (ha : LinearIndependent ℚ A.col)
    (same : columnLattice A = columnLattice B) (i : Fin n) :
    ∃ j, projectAway (rationalSpan (prefixLattice A i.val)) (B.col j) ≠ 0 := by
  by_contra! he
  obtain ⟨x,hx⟩ := mem_columnLattice.mp (same ▸ col_mem_columnLattice A i :
    A.col i ∈ columnLattice B)
  have h : rationalGS A i = 0 := by
    rw [rationalGS_eq_projectAway, ← hx, latticeMap_eq_sum, map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_zsmul, he, smul_zero]
  have hp := (linearIndependent_iff_gsLengthSq_pos A).mp ha i
  rw [gsLengthSq,h,zero_dotProduct] at hp
  exact (lt_irrefl _ hp)

/-- The comparison uses a column of B, even if the change producing A is very large. -/
theorem gs_comparison (ha : LinearIndependent ℚ A.col)
    (same : columnLattice A = columnLattice B) (flag : Adjacent.ExactFlag A) (i : Fin n) :
    ∃ j, gsLengthSq A i ≤ B.col j ⬝ᵥ B.col j := by
  obtain ⟨j,hj⟩ := projected_column ha same i
  let P := projectAway (rationalSpan (prefixLattice A i.val))
  have hm : P (B.col j) ∈ columnLattice (Projector.image A i.val) := by
    rw [Projector.columnLattice_image, mem_orthogonalQuotient, same]
    exact ⟨B.col j,col_mem_columnLattice B j,rfl⟩
  obtain ⟨x,hx⟩ := mem_columnLattice.mp hm
  have hne : x ≠ 0 := by
    intro h
    rw [h,map_zero] at hx
    exact hj hx.symm
  have h := flag i x hne
  rw [Projector.squares_eq, FlagStep.score_eq_dot, hx] at h
  refine ⟨j,h.trans ?_⟩
  exact le_of_le_of_eq (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
    mul_self_nonneg _)) (dotProduct_projectAway_add _ _)

theorem gs_abs (ha : LinearIndependent ℚ A.col)
    (same : columnLattice A = columnLattice B) (flag : Adjacent.ExactFlag A)
    (i : Fin n) (r : Fin m) : |rationalGS A i r| ≤ 2^(m + numBits B) := by
  obtain ⟨j,hj⟩ := gs_comparison ha same flag i
  have hcol : ShortBits.colBits B j ≤ numBits B := by
    rw [ShortBits.numBits_eq]
    exact Finset.single_le_sum (f := ShortBits.colBits B) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)
  have h (s : Fin m) : |B s j| ≤ 2^numBits B :=
    (ShortBits.entry_le_col B s j).trans (pow_le_pow_right₀ (by norm_num) hcol)
  rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs]
  calc
    _ ≤ gsLengthSq A i := by
      rw [sq]
      exact Finset.single_le_sum (f := fun s => rationalGS A i s * rationalGS A i s)
        (fun _ _ => mul_self_nonneg _) (Finset.mem_univ r)
    _ ≤ _ := hj
    _ ≤ ∑ _s : Fin m, ((2:ℚ)^numBits B)^2 := by
      apply Finset.sum_le_sum
      intro s _
      change B s j * B s j ≤ _
      rw [← sq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h s) _
    _ = (m : ℚ) * ((2:ℚ)^numBits B)^2 := by simp
    _ ≤ _ := by
      rw [pow_add, mul_pow]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have hm : (m : ℚ) ≤ 2^m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
      exact hm.trans (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide))

theorem changed_abs (ha : LinearIndependent ℚ A.col)
    (same : columnLattice A = columnLattice B) (flag : Adjacent.ExactFlag A)
    (small : IsSizeReduced A) (r : Fin m) (j : Fin n) :
    |A r j| ≤ 2^(n + (m + numBits B)) := by
  let M := (2:ℚ)^(m + numBits B)
  have h (i : Fin n) := gs_abs ha same flag i r
  have he := congrFun (rationalGS_eq_sub_sum A j) r
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply] at he
  have hc : ((Finset.Iio j).card : ℚ) ≤ n := by
    exact_mod_cast (Finset.card_le_univ (Finset.Iio j)).trans_eq (Fintype.card_fin n)
  have hs : |∑ i ∈ Finset.Iio j, gsCoeff A i j * rationalGS A i r| ≤ n * M := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _i ∈ Finset.Iio j, M := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) ((small i j (Finset.mem_Iio.mp hi)).trans
          (by norm_num))).trans (h i)
      _ = ((Finset.Iio j).card : ℚ) * M := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (by unfold M; positivity)
  have hn : (n : ℚ)+1 ≤ 2^n := by exact_mod_cast (show n+1 ≤ 2^n from Nat.lt_two_pow_self)
  rw [← sub_add_cancel (A r j) (∑ i ∈ Finset.Iio j, gsCoeff A i j * rationalGS A i r), ← he]
  apply (abs_add_le ..).trans
  refine (add_le_add (h j) hs).trans ?_
  rw [pow_add _ n (m + numBits B)]
  change M + n*M ≤ _ * M
  rw [add_comm, ← add_one_mul]
  exact mul_le_mul_of_nonneg_right hn (by unfold M; positivity)

theorem wire_room (hb : LinearIndependent ℚ B.col) (t : Fin m → ℚ) :
    basisExponent B + (n + (m + numBits B)) + 1 ≤ (cvpBits B t).length := by
  have h := Nat.mul_le_mul_right n (ShortBits.rank_le_rows B hb)
  have h' : n ≤ n*n := Nat.le_mul_self n
  rw [ShortBits.cvp_length_eq, ShortBits.svp_length_eq, ShortBits.basisExponent]
  omega

/-- The very same length L controls the integer transformation and the
changed rational presentation. No prior size hypothesis on U is required. -/
theorem input_widths (hb : LinearIndependent ℚ B.col)
    (coord : A = B * U.map (Int.castRingHom ℚ)) (hu : |U.det| = 1)
    (flag : Adjacent.ExactFlag A) (small : IsSizeReduced A) (t : Fin m → ℚ) :
    let L := (cvpBits B t).length
    (∀ i j, (U i j).natAbs.size ≤ L) ∧ (∀ r j, Fits L (A r j)) ∧ ∀ r, Fits L (t r) := by
  intro L
  have same : columnLattice A = columnLattice B :=
    (columnLattice_eq_iff_unimodular hb).mpr ⟨U,hu,coord⟩
  have bound := changed_abs (Tiny.change_independent hb coord hu) same flag small
  have cost := wire_room hb t
  let e := n + (m + numBits B)
  have hcol (j : Fin n) : B.mulVec (fun i => (U i j : ℚ)) = A.col j := by rw [coord]; rfl
  refine ⟨?_,?_,?_⟩
  · intro i j
    have hx := ShortBits.solution_abs_le B hb (fun l => (U l j : ℚ)) (u := e)
      (fun r => by rw [hcol]; exact bound r j) i
    exact (CenterBits.size_of_abs hx).trans cost
  · intro r j
    let D := denominator B 0
    have hd : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (denominator_pos B 0).ne'
    have hsize : (D : ℚ) ≤ 2^denBits B := by exact_mod_cast ShortBits.denominator_le B
    have hw : denBits B + e + 1 ≤ L := by
      unfold ShortBits.basisExponent at cost
      unfold e L
      omega
    apply Spine.Fits.mono _ hw
    apply ProjectionBits.fits_of_cleared hd (one_ne_zero : (1:ℚ) ≠ 0)
    · rw [one_mul]
      have he : ((∑ l, clear D (B r l) * U l j : ℤ) : ℚ) = D * A r j := by
        rw [Int.cast_sum, coord, Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Int.cast_mul, clear_eq _ (entry_dvd B 0 r l), mul_assoc]
        rfl
      apply ProjectionBits.cleared_iff.mpr
      refine ⟨_,he,?_⟩
      rw [he, abs_mul, Nat.abs_cast, pow_add]
      exact mul_le_mul hsize (bound r j) (abs_nonneg _) (by positivity)
    · apply ProjectionBits.cleared_iff.mpr
      refine ⟨D,by rw [Int.cast_natCast, mul_one],?_⟩
      rw [Int.cast_natCast, Nat.abs_cast]
      exact hsize.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right ..))
  · intro r
    exact CenterBits.fits_iff.mpr (ScalarBounds.ratBits_le.mpr ((Wire.cvpBits_bounds B t).target r))

#print axioms projected_column
#print axioms gs_comparison
#print axioms gs_abs
#print axioms wire_room
#print axioms changed_abs
#print axioms input_widths

end CVPRelease.MixedRadix
