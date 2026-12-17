module

public import LinftySVP.Preprocessing.RationalGS

@[expose] public section


/-!
# Choice-free descending rational rounding

Finite rational definitions and their proofs are adapted from FasterSVP commit
`d8186b6ad658de94fc5fc63c4c8027f9c1525904`, A4ProgramRoundCompileCompletionReduction.lean.
Only frozen mathematical modules and T21 adapters are imported, never the source
compiler chain. Definitions below use no real arithmetic or Classical.choose.
They are executable Lean functions; a public-RAM realization and its complete
instruction/bit-cost analysis remain separate obligations.
-/

namespace LinftySVP.Preprocessing

open FasterSVP.GDD26 FasterSVP.GDD26.A4Math InnerProductSpace

def roundingCoefficient {m d : ℕ} (B : Matrix (Fin m) (Fin d) ℚ)
    (v : Fin m → ℚ) (j : Fin d) : ℤ :=
  let g := rationalGS B j
  round ((v ⬝ᵥ g) / (g ⬝ᵥ g))

theorem roundingCoefficient_spec {m d : ℕ} (B : Matrix (Fin m) (Fin d) ℚ)
    (v : Fin m → ℚ) (j : Fin d) :
    2 * |inner ℝ (toE (v - (roundingCoefficient B v j : ℚ) • col B j)) (gs B j)| ≤
      ‖gs B j‖ ^ 2 := by
  by_cases hj : gs B j = 0
  · simp [hj]
  let x := (v ⬝ᵥ rationalGS B j) /
    (rationalGS B j ⬝ᵥ rationalGS B j)
  have hx : (x : ℝ) = inner ℝ (toE v) (gs B j) / ‖gs B j‖ ^ 2 := by
    dsimp [x]
    rw [Rat.cast_div, ← inner_toE, ← inner_toE, rationalGS_spec,
      real_inner_self_eq_norm_sq]
  have hr : |(x : ℝ) - (round x : ℝ)| ≤ 1 / 2 := by
    simpa only [Rat.round_cast] using abs_sub_round (x : ℝ)
  rw [toE_sub, toE_smul, inner_sub_left, real_inner_smul_left, inner_col_gs_self]
  change 2 * |inner ℝ (toE v) (gs B j) - (round x : ℝ) * ‖gs B j‖ ^ 2| ≤ _
  have he : inner ℝ (toE v) (gs B j) - (round x : ℝ) * ‖gs B j‖ ^ 2 =
      ((x : ℝ) - (round x : ℝ)) * ‖gs B j‖ ^ 2 := by
    rw [hx]
    field_simp
  rw [he, abs_mul, abs_of_pos (sq_pos_of_pos (norm_pos_iff.mpr hj))]
  nlinarith

def reductionCoefficients {m d : ℕ} (B : Matrix (Fin m) (Fin d) ℚ) :
    (r : ℕ) → r ≤ d → (Fin m → ℚ) → Fin d → ℤ
  | 0, _, _ => 0
  | r + 1, hr, v =>
    let j : Fin d := ⟨r, by omega⟩
    let a := roundingCoefficient B v j
    reductionCoefficients B r (by omega) (v - (a : ℚ) • col B j) + Pi.single j a

theorem reductionCoefficients_spec {m d : ℕ} (B : Matrix (Fin m) (Fin d) ℚ)
    (r : ℕ) (hr : r ≤ d) (v : Fin m → ℚ) :
    (∀ a, r ≤ a.val → reductionCoefficients B r hr v a = 0) ∧
    ∀ i : Fin d, i.val < r →
      2 * |inner ℝ (toE (v - B.mulVec
        (fun a => (reductionCoefficients B r hr v a : ℚ)))) (gs B i)| ≤
          ‖gs B i‖ ^ 2 := by
  induction r generalizing v with
  | zero => simp [reductionCoefficients]
  | succ r ih =>
    let j : Fin d := ⟨r, by omega⟩
    let a := roundingCoefficient B v j
    let z := reductionCoefficients B r (by omega) (v - (a : ℚ) • col B j)
    let z' : Fin d → ℤ := z + Pi.single j a
    obtain ⟨hz, hred⟩ := ih (by omega) (v - (a : ℚ) • col B j)
    have hdef : reductionCoefficients B (r+1) hr v = z' := rfl
    have hcorrection : B.mulVec (fun b => (z' b : ℚ)) =
        B.mulVec (fun b => (z b : ℚ)) + (a : ℚ) • col B j := by
      have he : (fun b => (z' b : ℚ)) =
          (fun b => (z b : ℚ)) + Pi.single j (a : ℚ) := by
        ext b
        by_cases hb : b = j <;> simp [z', hb]
      rw [he, Matrix.mulVec_add, Matrix.mulVec_single]
      ext b
      simp [col, Matrix.col_apply, mul_comm]
    rw [hdef]
    refine ⟨?_, ?_⟩
    · intro b hb
      have hbj : b ≠ j := by intro he; subst b; dsimp [j] at hb; omega
      simp [z', hbj, show z b = 0 from hz b (by omega)]
    · intro i hi
      rw [hcorrection]
      have he : v - (B.mulVec (fun b => (z b : ℚ)) + (a : ℚ) • col B j) =
          (v - (a : ℚ) • col B j) - B.mulVec (fun b => (z b : ℚ)) := by abel
      rw [he]
      by_cases hir : i.val < r
      · exact hred i hir
      · have hij : i = j := Fin.ext (by dsimp [j]; omega)
        subst i
        rw [toE_sub, inner_sub_left,
          inner_correction_gs_eq_zero B z hz j (by exact le_rfl), sub_zero]
        exact roundingCoefficient_spec B v j

/-- Only columns outside the fixed prefix are corrected. Each correction is
supported strictly before its own column, so the change is unit triangular. -/
def suffixCorrections {m d : ℕ} (B : Matrix (Fin m) (Fin d) ℚ) (r : ℕ) :
    Fin d → Fin d → ℤ := fun j =>
  if j.val < r then 0 else reductionCoefficients B j.val j.isLt.le (col B j)

def sizeReductionChange {m d : ℕ} (B : Matrix (Fin m) (Fin d) ℚ) (r : ℕ) :
    Matrix (Fin d) (Fin d) ℤ := 1 - Matrix.of (fun i j => suffixCorrections B r j i)

/-- Executable rational size reduction; no chosen real coefficient occurs. -/
def reduceSuffix {m d : ℕ} (B : Matrix (Fin m) (Fin d) ℚ) (r : ℕ) :
    Matrix (Fin m) (Fin d) ℚ := B * intMatrixRat (sizeReductionChange B r)

theorem suffixCorrections_supported {m d : ℕ} (B : Matrix (Fin m) (Fin d) ℚ) (r : ℕ)
    (j i : Fin d) (hji : j.val ≤ i.val) : suffixCorrections B r j i = 0 := by
  by_cases hj : j.val < r
  · simp [suffixCorrections, hj]
  · simpa only [suffixCorrections, ite_eq_right hj] using
      (reductionCoefficients_spec B j.val j.isLt.le (col B j)).1 i hji

theorem sizeReductionChange_isUnit {m d : ℕ} (B : Matrix (Fin m) (Fin d) ℚ) (r : ℕ) :
    IsUnit (sizeReductionChange B r).det := by
  have hdiag (j : Fin d) : sizeReductionChange B r j j = 1 := by
    simp [sizeReductionChange, suffixCorrections_supported B r j j le_rfl]
  have hupper : (sizeReductionChange B r).IsUpperTriangular := by
    intro a b hab
    have hne : a ≠ b := hab.ne'
    simp [sizeReductionChange, hne, suffixCorrections_supported B r b a hab.le]
  rw [Matrix.det_of_isUpperTriangular hupper]
  simp [hdiag]

theorem reduceSuffix_col {m d : ℕ} (B : Matrix (Fin m) (Fin d) ℚ) (r : ℕ) (j : Fin d) :
    col (reduceSuffix B r) j = col B j -
      B.mulVec (fun i => (suffixCorrections B r j i : ℚ)) := by
  ext t
  simp [reduceSuffix, sizeReductionChange, col, intMatrixRat, Matrix.mul_apply,
    Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, Matrix.one_apply]

theorem reduceSuffix_gs {m d : ℕ} (B : Matrix (Fin m) (Fin d) ℚ) (r : ℕ) :
    ∀ j, gs (reduceSuffix B r) j = gs B j :=
  gs_eq_of_triangular_corrections B (reduceSuffix B r) (suffixCorrections B r)
    (suffixCorrections_supported B r) (reduceSuffix_col B r)

theorem reduceSuffix_fixedPrefix {m d : ℕ} (B : Matrix (Fin m) (Fin d) ℚ) (r : ℕ)
    (j : Fin d) (hj : j.val < r) : col (reduceSuffix B r) j = col B j := by
  rw [reduceSuffix_col]
  have hz : (fun i => (suffixCorrections B r j i : ℚ)) = 0 := by
    ext i
    simp [suffixCorrections, hj]
  rw [hz, Matrix.mulVec_zero, sub_zero]

theorem reduceSuffix_sizeReduced {m d : ℕ} (B : Matrix (Fin m) (Fin d) ℚ) (r : ℕ)
    (hprefix : ∀ i j : Fin d, i < j → j.val < r →
      2 * |inner ℝ (toE (col B j)) (gs B i)| ≤ ‖gs B i‖ ^ 2) :
    SizeReduced (reduceSuffix B r) := by
  intro i j hij
  rw [reduceSuffix_gs]
  by_cases hj : j.val < r
  · rw [reduceSuffix_fixedPrefix B r j hj]
    exact hprefix i j hij hj
  · rw [reduceSuffix_col]
    simpa only [suffixCorrections, ite_eq_right hj] using
      (reductionCoefficients_spec B j.val j.isLt.le (col B j)).2 i hij

end LinftySVP.Preprocessing
