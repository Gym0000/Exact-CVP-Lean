import ExactCVP.ReleaseGramIntegerWork

/-!
# Endpoint theorems and concrete checks

The rectangular example exercises signed exact divisions by 5 and 9,
nontrivial frozen columns, and a target outside the column span.
-/

namespace CVPRelease.GramInteger

open GramCore CVPBase RationalChart
open scoped Matrix

variable {m n k : ℕ} {A : Data m n}

/-- With no columns, even a call past the final cut returns the initial table. -/
theorem no_columns (A : Data m 0) (t : Column m) (k : ℕ) :
    run A t k = ⟨1, A, t⟩ ∧ projectOff (basis A) 0 (GramCore.cast t) = GramCore.cast t :=
  ⟨run_stable A t (Nat.zero_le k), projectOff_zero _ _⟩

/-- Both the ambient dimension and the input width may be zero. -/
theorem empty_case (A : Data 0 0) (t : Column 0) :
    (run A t 0).denom = 1 ∧ Correct A t le_rfl (run A t 0) ∧
      storeBits 0 0 0 = 2 ∧ Bounded 0 2 (run A t 0) :=
  ⟨rfl, Correct.zero A t, rfl, run_bounded (A := A) (t := t) (B := 0)
    linearIndependent_empty_type (fun j => Fin.elim0 j) (fun r => Fin.elim0 r) 0⟩

theorem cast_zero_iff (x : Column m) : GramCore.cast x = 0 ↔ x = 0 := by
  have hz : GramCore.cast (0 : Column m) = 0 := by
    funext r
    simp [GramCore.cast_eq]
  rw [← hz, cast_injective.eq_iff]

/-- The integer target vanishes precisely on the rational prefix span. -/
theorem target_zero_iff (hA : LinearIndependent ℚ (basis A).col) (t : Column m) (hk : k ≤ n) :
    (run A t k).target = 0 ↔
      GramCore.cast t ∈ rationalSpan (prefixLattice (basis A) k) := by
  have h := (run_correct hA t hk).target
  unfold Scaled at h
  rw [← cast_zero_iff, h, smul_eq_zero, or_iff_right (prefix_pos hA hk).ne',
    projectOff_eq, ← LinearMap.mem_ker, ker_projectAway]

theorem full_target_zero_iff (hA : LinearIndependent ℚ (basis A).col) (t : Column m) :
    (run A t n).target = 0 ↔ GramCore.cast t ∈ rationalSpan (columnLattice (basis A)) := by
  rw [target_zero_iff hA t le_rfl, prefixLattice_of_le _ le_rfl]

/-- An original column supplied as a target disappears when it is consumed.
At the same time the pivot slot keeps the nonzero orthogonal direction. -/
theorem pivot_as_target (hA : LinearIndependent ℚ (basis A).col) (i : Fin n) :
    (run A (A i) (i.val + 1)).target = 0 ∧ (run A (A i) (i.val + 1)).cols i ≠ 0 := by
  constructor
  · rw [target_zero_iff hA _ i.isLt, rationalSpan_prefixLattice, ← basis_col]
    exact mem_prefixSpan ℚ _ (Nat.lt_succ_self i.val)
  · have h := ((run_correct hA (A i) i.isLt).frozen i (Nat.lt_succ_self _)).diagonal_pos hA
    intro hz
    simp [hz, dot_eq] at h

-- The columns are (1,2,0,0), (1,0,1,0), (1,1,0,1).
private def sample : Data 4 3 := fun j r =>
  match j.val, r.val with
  | _, 0 | 1, 2 | 2, 1 | 2, 3 => 1
  | 0, 1 => 2
  | _, _ => 0

private def sampleTarget : Column 4 := fun r =>
  match r.val with
  | 0 => -1
  | 1 => 2
  | 2 => 3
  | _ => -2

/-- Check the scales, both branches of the column update, and all final
target coordinates by evaluation of the supplied integer program. -/
theorem rectangular_values :
    let a := run sample sampleTarget 0
    let b := run sample sampleTarget 1
    let c := run sample sampleTarget 2
    let d := run sample sampleTarget 3
    a.denom = 1 ∧ b.denom = 5 ∧ c.denom = 9 ∧ d.denom = 10 ∧
    b.cols 1 1 = -2 ∧ c.cols 2 2 = -2 ∧ d.cols 0 1 = 2 ∧
    d.cols 1 1 = -2 ∧ d.cols 2 3 = 9 ∧
    d.target 0 = -16 ∧ d.target 1 = 8 ∧ d.target 2 = 16 ∧ d.target 3 = 8 := by
  decide

/-- Pairing with a stored residual would give 35 in place of 7. The
negative numerator in the next step is also divided with zero remainder. -/
theorem signed_divisions :
    let b := run sample sampleTarget 1
    let c := run sample sampleTarget 2
    let v := b.cols 1
    let u := c.cols 2
    let p := dot v (sample 1) * b.cols 2 1 - dot v (sample 2) * v 1
    let q := dot u (sample 2) * c.target 0 - dot u sampleTarget * u 0
    dot v sampleTarget = 7 ∧ dot v b.target = 35 ∧ dot u sampleTarget = -28 ∧
    p = -5 ∧ p % b.denom = 0 ∧ p / b.denom = -1 ∧
    q = -144 ∧ q % c.denom = 0 ∧ q / c.denom = -16 := by
  decide

/-- The single final table recovers reduced, nonintegral GS data. -/
theorem rectangular_readout :
    let s := run sample sampleTarget 3
    gsVector sample s 2 0 = ⟨2, 9, by decide, by decide⟩ ∧
    lengthSq sample s 1 = ⟨9, 5, by decide, by decide⟩ ∧
    lengthSq sample s 2 = ⟨10, 9, by decide, by decide⟩ ∧
    coordinate sample s 1 (sample 2) = ⟨2, 9, by decide, by decide⟩ ∧
    coordinate sample s 1 sampleTarget = ⟨7, 9, by decide, by decide⟩ ∧
    coordinate sample s 2 sampleTarget = ⟨-14, 5, by decide, by decide⟩ ∧
    unscale s.denom s.target 0 = ⟨-8, 5, by decide, by decide⟩ := by
  decide

/-- Check the rank and off-span hypotheses mathematically, then instantiate
the exact transition theorem at a cut with a nontrivial divisor. -/
theorem outside_span :
    LinearIndependent ℚ (basis sample).col ∧
    GramCore.cast sampleTarget ∉ rationalSpan (columnLattice (basis sample)) ∧
    ExactStep sample sampleTarget 1 (run sample sampleTarget 1) (run sample sampleTarget 2) := by
  have ha : LinearIndependent ℚ (basis sample).col := by
    rw [linearIndependent_iff_gsLengthSq_pos]
    intro j
    rw [← Exact.lengthSq_eq]
    fin_cases j <;> decide
  refine ⟨ha, ?_, run_step_exact ha sampleTarget 1⟩
  intro h
  have hz := (full_target_zero_iff ha sampleTarget).mpr h
  exact (by decide : (run sample sampleTarget 3).target 0 ≠ 0) (congrFun hz 0)

#print axioms sample
#print axioms sampleTarget

-- Columns (2,1,0) and (1,0,0) span a unimodular coordinate plane.
private def shortPair : Data 3 2 := fun j r =>
  match j.val, r.val with
  | 0, 0 => 2
  | 0, 1 | 1, 0 => 1
  | _, _ => 0

/-- The next determinant can be smaller than the divisor. The squared
length is 1/5, and the surviving off-plane coordinate is divided exactly. -/
theorem decreasing_scale :
    let t : Column 3 := fun r => match r.val with | 0 => 0 | 1 => -1 | _ => -3
    let s := run shortPair t 1
    let s' := run shortPair t 2
    s.denom = 5 ∧ s'.denom = 1 ∧ s.target 2 = -15 ∧
    s'.target 0 = 0 ∧ s'.target 1 = 0 ∧ s'.target 2 = -3 ∧
    lengthSq shortPair s' 1 = ⟨1, 5, by decide, by decide⟩ := by
  decide

#print axioms shortPair

end CVPRelease.GramInteger
