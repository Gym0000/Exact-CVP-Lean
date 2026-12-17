import LinftySVP.Layered.Proofs.C5.Arithmetic
import Mathlib
import ExactCVP.ReleaseCompletionSpan

/-!
# Primitive completion for the host C5 executable

`completion_spec` recovers the earlier C5 statement. The host lacks the
earlier `primitiveCoeffs` declaration, so its integer quotient is defined here
and related to the normalized finite gcd. `completion_spec_strong` includes
the reverse-order span certificate. See `completion_span_iff` for the exact
per-coordinate condition when the input begins with zeros.
-/

namespace CVPRelease.Completion

open LinftySVP.Layered.Main
open LinftySVP.Layered.Main.C5

variable {d : ℕ}

/-- Compute the nonnegative gcd of the coefficients in index order. -/
def coeffGcd (z : Coeff d) : ℤ :=
  (List.finRange d).foldl (fun g i => (Int.gcd g (z i) : ℤ)) 0

/-- The primitive part uses integer division by the common gcd. At zero
this returns zero, whereas completion still returns a unimodular matrix. -/
def primitiveCoeffs (z : Coeff d) : Coeff d :=
  fun i => z i / coeffGcd z

theorem coeffGcd_eq (z : Coeff d) : coeffGcd z = Finset.univ.gcd z := by
  let S (k : ℕ) := Finset.univ.filter (fun i : Fin d => i.val < k)
  have full : S d = Finset.univ := Finset.eq_univ_of_forall fun i => by simp [S]
  rw [← full]
  apply ArithmeticProof.fold_indices (fun (g : ℤ) i => (Int.gcd g (z i) : ℤ)) 0
    (fun k g => g = (S k).gcd z)
  · simp [S]
  · intro j g hg
    have next : S (j.val + 1) = insert j (S j.val) := by
      ext i
      simp only [S, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
      omega
    rw [Int.coe_gcd, hg, next, Finset.gcd_insert, gcd_comm]

theorem primitiveCoeffs_apply (z : Coeff d) (i : Fin d) :
    primitiveCoeffs z i = z i / Finset.univ.gcd z := by
  rw [primitiveCoeffs, coeffGcd_eq]

/-- Exact reconstruction over the integers, also for the zero vector. -/
theorem gcd_smul_primitiveCoeffs (z : Coeff d) :
    Finset.univ.gcd z • primitiveCoeffs z = z := by
  funext i
  rw [Pi.smul_apply, smul_eq_mul, primitiveCoeffs_apply]
  exact Int.mul_ediv_cancel_of_dvd (Finset.gcd_dvd (Finset.mem_univ i))

/-- The empty input dimension and the all-zero input need no exceptions. -/
theorem completion_unit (z : Coeff d) : IsUnit (C5.completion z).det := by
  by_cases hd : 0 < d
  · exact (Fold.result z hd).2.1
  · simp [C5.completion, hd]

/-- Even for the zero vector, the scaled first column recovers the input. -/
theorem gcd_smul_completion_col (z : Coeff d) (hd : 0 < d) :
    Finset.univ.gcd z • (C5.completion z).col ⟨0,hd⟩ = z := by
  funext i
  rw [Pi.smul_apply, smul_eq_mul, mul_comm, Matrix.col_apply]
  simpa only [Finset.mem_univ, ite_true] using (Fold.result z hd).2.2.1 i

/-- Each column of the computed change of basis has normalized gcd one.
The corresponding row of its integer inverse gives a Bézout certificate. -/
theorem completion_col_primitive (z : Coeff d) (j : Fin d) :
    Finset.univ.gcd ((C5.completion z).col j) = 1 := by
  let W := C5.completion z
  have eq := congrArg (fun M : Change d => M j j) (Matrix.nonsing_inv_mul W (completion_unit z))
  change (W⁻¹ * W) j j = (1 : Change d) j j at eq
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at eq
  rw [← Finset.normalize_gcd, normalize_eq_one, isUnit_iff_dvd_one, ← eq]
  exact Finset.dvd_sum fun i hi => dvd_mul_of_dvd_right (Finset.gcd_dvd hi) _

/-- Vector form of the primitive lift, allowing any number of leading zeros. -/
theorem completion_first (z : Coeff d) (hz : z ≠ 0) (hd : 0 < d) :
    (C5.completion z).col ⟨0,hd⟩ = primitiveCoeffs z := by
  have nz : Finset.univ.gcd z ≠ 0 := fun e => hz (funext fun i =>
    Finset.gcd_eq_zero_iff.mp e i (Finset.mem_univ i))
  funext i
  rw [primitiveCoeffs_apply]
  apply Int.eq_ediv_of_mul_eq_left nz
  rw [mul_comm]
  exact congrFun (gcd_smul_completion_col z hd) i

/-- GDD26 Appendix A.4, in the form of the earlier C5 `completion_spec`. -/
theorem completion_spec (z : Coeff d) (hz : z ≠ 0) (hd : 0 < d) :
    IsUnit (C5.completion z).det ∧
      ∀ i, C5.completion z i ⟨0,hd⟩ = primitiveCoeffs z i :=
  ⟨completion_unit z, fun i => congrFun (completion_first z hz hd) i⟩

/-- The normalized coefficients have gcd one whenever the input is nonzero. -/
theorem primitiveCoeffs_gcd (z : Coeff d) (hz : z ≠ 0) :
    Finset.univ.gcd (primitiveCoeffs z) = 1 := by
  have hd : 0 < d := by
    by_contra h
    exact hz (funext fun i => (h (Nat.zero_lt_of_lt i.isLt)).elim)
  rw [← completion_first z hz hd]
  exact completion_col_primitive z _

/-- The reverse-order HKZ interface. All vectors, multipliers and spans in
this statement are integral. No rank or determinant assumption is needed. -/
theorem completion_spec_strong (z : Coeff d) (hd : 0 < d) (hz : z ⟨0,hd⟩ ≠ 0) :
    IsUnit (C5.completion z).det ∧
    (C5.completion z).col ⟨0,hd⟩ = primitiveCoeffs z ∧
    Finset.univ.gcd (primitiveCoeffs z) = 1 ∧
    Finset.univ.gcd z • primitiveCoeffs z = z ∧
    ∀ j : Fin d, 0 < j.val →
      ∃ a : ℤ, 1 ≤ a ∧
        ∃ v ∈ Submodule.span ℤ ((C5.completion z).col '' {l | l = ⟨0,hd⟩ ∨ j < l}),
          a • (C5.completion z).col j = Pi.single j 1 + v := by
  have ne : z ≠ 0 := fun h => hz (congrFun h ⟨0,hd⟩)
  exact ⟨completion_unit z, completion_first z ne hd, primitiveCoeffs_gcd z ne,
    gcd_smul_primitiveCoeffs z, completion_span z hd hz⟩

/-- The positive-scale property holds simultaneously at every non-pivot
column precisely for a nonzero pivot or the all-zero input. -/
theorem completion_span_all_iff (z : Coeff d) (hd : 0 < d) :
    (∀ j : Fin d, 0 < j.val →
      ∃ a : ℤ, 1 ≤ a ∧
        ∃ v ∈ Submodule.span ℤ ((C5.completion z).col '' {l | l = ⟨0,hd⟩ ∨ j < l}),
          a • (C5.completion z).col j = Pi.single j 1 + v) ↔
    z ⟨0,hd⟩ ≠ 0 ∨ z = 0 := by
  constructor
  · intro all
    by_cases pivot : z ⟨0,hd⟩ = 0
    · right
      funext j
      change z j = 0
      induction j using WellFoundedLT.induction with
      | ind j ih =>
        rcases Nat.eq_zero_or_pos j.val with first | hj
        · exact (show j = ⟨0,hd⟩ from Fin.ext first) ▸ pivot
        rcases (completion_span_iff z hd j hj).mp (all j hj) with zero | ⟨i, ij, nz⟩
        · exact zero
        · exact (nz (ih i ij)).elim
    · exact .inl pivot
  · rintro (hz | rfl) j hj
    · exact completion_span z hd hz j hj
    · exact (completion_span_iff 0 hd j hj).mpr (.inl rfl)

/-- A linear map killing the pivot and later complements removes the entire
correction. This includes projection after mapping into an ambient lattice. -/
theorem completion_map_eq {E : Type*} [AddCommGroup E]
    (z : Coeff d) (hd : 0 < d) (j : Fin d) (hj : 0 < j.val)
    (L : Coeff d →ₗ[ℤ] E)
    (kill : ∀ l : Fin d, l = ⟨0,hd⟩ ∨ j < l → L ((C5.completion z).col l) = 0) :
    multiplier ((Finset.Iio j).gcd z) (z j) • L ((C5.completion z).col j) =
      L (Pi.single j 1) := by
  obtain ⟨v, hv, eq⟩ := completion_relation z hd j hj
  have sub : Submodule.span ℤ ((C5.completion z).col '' {l | l = ⟨0,hd⟩ ∨ j < l}) ≤
      LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l, hl, rfl⟩
    exact kill l hl
  have zero : L v = 0 := sub hv
  rw [← map_smul, eq, map_add, zero, add_zero]

/-- In reverse column order the projected length cannot increase. There is
no norm bound on the projection itself in the hypotheses. -/
theorem completion_projected_norm_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (z : Coeff d) (hd : 0 < d) (hz : z ⟨0,hd⟩ ≠ 0) (j : Fin d) (hj : 0 < j.val)
    (L : Coeff d →ₗ[ℤ] E)
    (kill : ∀ l : Fin d, l = ⟨0,hd⟩ ∨ j < l → L ((C5.completion z).col l) = 0) :
    ‖L ((C5.completion z).col j)‖ ≤ ‖L (Pi.single j 1)‖ := by
  let a := multiplier ((Finset.Iio j).gcd z) (z j)
  have ha : 1 ≤ a := (multiplier_pos_iff z j).mpr (.inr ⟨⟨0,hd⟩, hj, hz⟩)
  have hr : (1 : ℝ) ≤ a := by exact_mod_cast ha
  calc
    _ ≤ (a : ℝ) * ‖L ((C5.completion z).col j)‖ :=
      le_mul_of_one_le_left (norm_nonneg _) hr
    _ = ‖a • L ((C5.completion z).col j)‖ := by
      rw [norm_zsmul ℝ, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hr)]
    _ = _ := congrArg norm (completion_map_eq z hd j hj L kill)

end CVPRelease.Completion
