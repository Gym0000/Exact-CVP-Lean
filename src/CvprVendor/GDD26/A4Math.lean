module

public import CvprVendor.GDD26.A4MathBounds
public import CvprVendor.GDD26.A4MathCompletion
public import CvprVendor.GDD26.A4MathProjection
public import CvprVendor.GDD26.A4MathGS
public import CvprVendor.GDD26.A4MathShortest
public import CvprVendor.GDD26.A4MathSizeReduction

@[expose] public section


/-!
# The geometric iteration of GDD26, Appendix A.4

## Modelling notes

This file uses the project's rational column matrices, intrinsic Gram covolume,
successive minima, and real Gram–Schmidt vectors. A round at zero-based index `j`
has prefix length `j.val` and projected rank `n - j.val`. Its projection is the
explicit rational matrix `I - F (Fᵀ F)⁻¹ Fᵀ`, including the empty prefix.

`RoundSelection` records the mathematical interface of one oracle selection,
primitive completion, and reduction. The selected Gram–Schmidt length may be
smaller than the oracle vector's length because division by the coefficient gcd
shortens it. `iteration_of_selections` proves the abstract iteration from these
round interfaces, using the proved bounds on projected minima and determinants.
It assumes no word-RAM program, running time, or encoding bound.

`GeometricPreprocOk` is exactly the basis, size-reduction, and length part of
`PreprocOk`. Its existence is proved using exact shortest vectors in every
projected rank, followed by integer size reduction preserving all GS vectors.
This gives the stronger geometric bound `lambdaN B0`; multiplication by `H n k`
then gives the advertised statement. This noncomputable existence argument has
no running-time or encoding claim and does not replace the ALNS20 branch in the
word-RAM implementation. The helper files prove projection, scalar bounds,
primitive completion, shortest-vector attainment, and size reduction.
-/

noncomputable section

namespace CvprFasterSVP.GDD26.A4Math

/-- The geometric output property of Proposition 3.2, without encoding or resources. -/
def GeometricPreprocOk {n : ℕ} (B0 B : Matrix (Fin n) (Fin n) ℚ) (bound : ℝ) : Prop :=
  SameLattice B B0 ∧ SizeReduced B ∧ ∀ j, ‖gs B j‖ ≤ bound

/-- The columns preceding the next selection. -/
def prefixColumns {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (j : Fin n) :
    Matrix (Fin n) (Fin j.val) ℚ :=
  fun r s => B r ⟨s.val, lt_trans s.isLt j.isLt⟩

/-- The columns still available for selection, including column `j`. -/
def suffixColumns {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (j : Fin n) :
    Matrix (Fin n) (Fin (n - j.val)) ℚ :=
  fun r s => B r ⟨j.val + s.val, by omega⟩

/-- The actual rational projected suffix used in the round at `j`. -/
def remainingBasis {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (j : Fin n) :
    Matrix (Fin n) (Fin (n - j.val)) ℚ :=
  A4.projectedBasis (prefixColumns B j) (suffixColumns B j)

/-- **Proposition 3.2, proof in Appendix A.4:** "Replacing the remaining basis by
this completion fixes the selected vector while preserving a basis of Γ, so the next projected lattice
is discrete." The projected suffix has independent columns in the `n - j.val` indexing. -/
theorem fullColRank_remainingBasis {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ)
    (hB : B.det ≠ 0) (j : Fin n) : FullColRank (remainingBasis B j) := by
  rcases j with ⟨i, hi⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi.le
  let e : Fin (i + d - i) ≃ Fin d := finCongr (Nat.add_sub_cancel_left i d)
  have hp : prefixColumns B ⟨i,hi⟩ = A4.prefixBlock (i := i) (d := d) B := rfl
  have hc : col (remainingBasis B ⟨i,hi⟩) =
      (col (A4.projectedBasis (A4.prefixBlock (i := i) (d := d) B)
        (A4.suffix (i := i) (d := d) B))) ∘ e := by
    funext a
    unfold remainingBasis
    rw [hp]
    rfl
  rw [FullColRank, hc]
  exact (A4.fullColRank_projected_suffix (i := i) (d := d) B hB).comp e e.injective

/-- **Proposition 3.2, proof in Appendix A.4:** "Λ = (πD)Zd = πΓ".
Reindexing coefficient columns by an equivalence preserves their integer lattice. -/
theorem lattice_eq_of_col_equiv {m d e : ℕ}
    (A : Matrix (Fin m) (Fin d) ℚ) (C : Matrix (Fin m) (Fin e) ℚ)
    (f : Fin d ≃ Fin e) (hcol : ∀ a, col A a = col C (f a)) : lattice A = lattice C := by
  classical
  have hmul (z : Fin d → ℤ) : A.mulVec (fun a => (z a : ℚ)) =
      C.mulVec (fun b => (z (f.symm b) : ℚ)) := by
    funext r
    change (∑ a, A r a * (z a : ℚ)) = ∑ b, C r b * (z (f.symm b) : ℚ)
    apply Fintype.sum_equiv f
    intro a
    simp only [f.symm_apply_apply]
    exact congrArg (fun t : ℚ => t * (z a : ℚ)) (congrFun (hcol a) r)
  ext v
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨fun b => z (f.symm b), (hmul z).symm⟩
  · rintro ⟨z, rfl⟩
    refine ⟨fun a => z (f a), ?_⟩
    simpa only [f.apply_symm_apply] using hmul (fun a => z (f a))

/-- **Proposition 3.2, proof in Appendix A.4:** "Λ = (πD)Zd = πΓ".
This identifies the actual projected suffix with the image of the full lattice. -/
theorem lattice_remainingBasis {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ)
    (hB : B.det ≠ 0) (j : Fin n) : lattice (remainingBasis B j) =
      (A4.orthogonalProjection (prefixColumns B j)).mulVec '' lattice B := by
  rcases j with ⟨i, hi⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi.le
  let e : Fin (i + d - i) ≃ Fin d := finCongr (Nat.add_sub_cancel_left i d)
  have hp : prefixColumns B ⟨i,hi⟩ = A4.prefixBlock (i := i) (d := d) B := rfl
  have hc : ∀ a, col (remainingBasis B ⟨i,hi⟩) a =
      col (A4.projectedBasis (A4.prefixBlock (i := i) (d := d) B)
        (A4.suffix (i := i) (d := d) B)) (e a) := by
    intro a
    unfold remainingBasis
    rw [hp]
    rfl
  rw [lattice_eq_of_col_equiv _ _ e hc, hp]
  exact A4.lattice_projected_suffix B hB

/-- **Proposition 3.2, proof in Appendix A.4:** "The projections of n independent vectors of length at most λn (Γ) span the remaining space.
Choose d independent projections." -/
theorem succMin_remainingBasis_le_lambdaN {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℚ) (hB : B.det ≠ 0) (j : Fin n) :
    succMin (remainingBasis B j) (n-j.val) ≤ lambdaN B := by
  have hF : FullColRank (prefixColumns B j) :=
    prefixMatrix_fullColRank B (Matrix.linearIndependent_cols_of_det_ne_zero hB) j
  exact A4.succMin_projectedBasis_le_lambdaN B (prefixColumns B j) (suffixColumns B j)
    (by have := j.isLt; omega) (by have := j.isLt; omega) hB hF
    (fullColRank_remainingBasis B hB j) (lattice_remainingBasis B hB j)

/-- **Proposition 3.2, proof in Appendix A.4:** "For d ≤ k, exact SVP gives the stronger bound ∥b∗i+1 ∥ ≤ λn (Γ)." -/
theorem lambda1_remainingBasis_le_lambdaN {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℚ) (hB : B.det ≠ 0) (j : Fin n) :
    lambda1 (remainingBasis B j) ≤ lambdaN B :=
  (lambda1_le_succMin _ (fullColRank_remainingBasis B hB j)
    (by have := j.isLt; omega)).trans (succMin_remainingBasis_le_lambdaN B hB j)

/-- **Proposition 3.2, proof in Appendix A.4:** "The projections of n independent vectors of length at most λn (Γ) span the remaining space."
In positive dimension each radius in the definition of the last minimum is nonnegative. -/
theorem lambdaN_nonneg {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) :
    0 ≤ lambdaN B := by
  cases n with
  | zero => simp [lambdaN, succMin]
  | succ n =>
    apply Real.sInf_nonneg
    rintro r ⟨v, _, _, hr⟩
    exact (Real.sqrt_nonneg _).trans (hr 0)

/-- **Proposition 3.2, proof in Appendix A.4:** "Replacing the remaining basis by
this completion fixes the selected vector while preserving a basis of Γ,".
For square generators of the same lattice, nonsingularity is preserved. -/
theorem det_ne_zero_of_sameLattice {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℚ}
    (h : SameLattice A B) (hB : B.det ≠ 0) : A.det ≠ 0 := by
  classical
  have hcols : ∀ j, ∃ z : Fin n → ℤ,
      A.mulVec (fun i => (z i : ℚ)) = col B j := by
    intro j
    have hmem := col_mem_lattice B j
    rw [← h] at hmem
    exact hmem
  choose z hz using hcols
  let U : Matrix (Fin n) (Fin n) ℚ := fun i j => (z j i : ℚ)
  have heq : B = A * U := by
    ext i j
    exact (congrFun (hz j) i).symm
  rw [heq, Matrix.det_mul] at hB
  exact (mul_ne_zero_iff.mp hB).1

/-- **Proposition 3.2, proof in Appendix A.4:** "Replacing the remaining basis by
this completion fixes the selected vector while preserving a basis of Γ,".
The last successive minimum therefore remains the one of the original lattice. -/
theorem lambdaN_eq_of_sameLattice {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℚ}
    (h : SameLattice A B) : lambdaN A = lambdaN B := by
  unfold lambdaN succMin
  rw [show lattice A = lattice B from h]

/-- **Proposition 3.2, proof in Appendix A.4:** "Divide the output coefficient vector by the gcd of its
coordinates. This shortens the vector and makes it primitive."
"The prefix is kept fixed throughout, so its Gram–Schmidt vectors are
preserved."
After a primitive lift, the next Gram–Schmidt vector is no longer than the
projected oracle output with the original coefficient vector. -/
theorem primitive_lift_gs_bound {n : ℕ}
    (before after : Matrix (Fin n) (Fin n) ℚ) (j : Fin n)
    (hbefore : before.det ≠ 0) (hlattice : SameLattice after before)
    (hprefix : ∀ q : Fin n, q.val < j.val → col after q = col before q)
    (z : Fin (n - j.val) → ℤ) (hz : z ≠ 0)
    (hcol : col after j = (suffixColumns before j).mulVec
      (fun a => (primitiveCoeffs z a : ℚ))) :
    ‖gs after j‖ ≤ norm ((remainingBasis before j).mulVec (fun a => (z a : ℚ))) := by
  rw [gs_norm_eq_projected_prefix_of_det_ne_zero after
    (det_ne_zero_of_sameLattice hlattice hbefore) j]
  have hp : prefixMatrix after j = prefixMatrix before j := by
    ext r a
    exact congrFun (hprefix ⟨a.val, lt_trans a.isLt j.isLt⟩ a.isLt) r
  rw [hp, hcol, Matrix.mulVec_mulVec]
  exact norm_primitiveCoeffs_le (remainingBasis before j) z hz

/-- **Proposition 3.2, proof in Appendix A.4:** "Divide the output coefficient vector by the gcd of its
coordinates. This shortens the vector and makes it primitive. Successive extended-gcd operations
give a unimodular completion with polynomial description length. Replacing the remaining basis by
this completion fixes the selected vector while preserving a basis of Γ,".
This is the geometric part of the completion, without a complexity assertion. -/
theorem exists_primitive_lift {n : ℕ}
    (before : Matrix (Fin n) (Fin n) ℚ) (hbefore : before.det ≠ 0)
    (j : Fin n) (v : Fin n → ℚ)
    (hv : v ∈ lattice (remainingBasis before j)) (hv0 : v ≠ 0) :
    ∃ after : Matrix (Fin n) (Fin n) ℚ,
      SameLattice after before ∧
      (∀ q : Fin n, q.val < j.val → col after q = col before q) ∧
      ‖gs after j‖ ≤ norm v := by
  rcases j with ⟨i, hi⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi.le
  let e : Fin (i + d - i) ≃ Fin d := finCongr (Nat.add_sub_cancel_left i d)
  have hp : prefixColumns before ⟨i, hi⟩ =
      A4.prefixBlock (i := i) (d := d) before := rfl
  have hc : ∀ a, col (remainingBasis before ⟨i, hi⟩) a =
      col (A4.projectedBasis (A4.prefixBlock (i := i) (d := d) before)
        (A4.suffix (i := i) (d := d) before)) (e a) := by
    intro a
    unfold remainingBasis
    rw [hp]
    rfl
  rw [lattice_eq_of_col_equiv _ _ e hc] at hv
  obtain ⟨z, hz⟩ := hv
  change (A4.projectedBasis (A4.prefixBlock (i := i) (d := d) before)
    (A4.suffix (i := i) (d := d) before)).mulVec (fun a => (z a : ℚ)) = v at hz
  have hz0 : z ≠ 0 := by
    intro hz0
    subst z
    change (A4.projectedBasis (A4.prefixBlock (i := i) (d := d) before)
      (A4.suffix (i := i) (d := d) before)).mulVec (0 : Fin d → ℚ) = v at hz
    rw [Matrix.mulVec_zero] at hz
    exact hv0 hz.symm
  obtain ⟨after, hlat, _, hprefix, _, hcol⟩ :=
    suffix_primitive_completion (i := i) (d := d) (by omega) before
      (Matrix.linearIndependent_cols_of_det_ne_zero hbefore) z hz0
  have hpre : ∀ q : Fin (i + d), q.val < i → col after q = col before q := by
    intro q hq
    exact hprefix ⟨q.val, hq⟩
  refine ⟨after, hlat, hpre, ?_⟩
  rw [gs_norm_eq_projected_prefix_of_det_ne_zero after
    (det_ne_zero_of_sameLattice hlat hbefore) ⟨i, hi⟩]
  have hpm : prefixMatrix after ⟨i, hi⟩ =
      A4.prefixBlock (i := i) (d := d) before := by
    ext r a
    exact congrFun (hpre ⟨a.val, lt_trans a.isLt hi⟩ a.isLt) r
  have hidx : ((⟨0, by omega⟩ : Fin d).natAdd i) = (⟨i, hi⟩ : Fin (i + d)) := by
    apply Fin.ext
    simp
  rw [hidx] at hcol
  rw [hpm, hcol]
  change norm ((A4.orthogonalProjection (A4.prefixBlock (i := i) (d := d) before)).mulVec
    ((A4.suffix (i := i) (d := d) before).mulVec
      (fun a => (primitiveCoeffs z a : ℚ)))) ≤ norm v
  rw [Matrix.mulVec_mulVec, ← hz]
  exact norm_primitiveCoeffs_le
    (A4.projectedBasis (A4.prefixBlock (i := i) (d := d) before)
      (A4.suffix (i := i) (d := d) before)) z hz0

/-- **Proposition 3.2, proof in Appendix A.4:** "Later operations preserve each
selected Gram–Schmidt vector, proving the geometric conclusion of Proposition 3.2."
The invariant holds for any finite sequence of basis-preserving rounds with bounded selections. -/
theorem iteration_invariant {n : ℕ} (B0 : Matrix (Fin n) (Fin n) ℚ)
    (B : ℕ → Matrix (Fin n) (Fin n) ℚ) (bound : ℝ)
    (hstart : B 0 = B0)
    (hlattice : ∀ t < n, SameLattice (B (t + 1)) (B t))
    (hprefix : ∀ t < n, ∀ j : Fin n, j.val < t → gs (B (t + 1)) j = gs (B t) j)
    (hselected : ∀ j : Fin n, ‖gs (B (j.val + 1)) j‖ ≤ bound) :
    SameLattice (B n) B0 ∧ ∀ j, ‖gs (B n) j‖ ≤ bound := by
  have hinv : ∀ t, t ≤ n → SameLattice (B t) B0 ∧
      ∀ j : Fin n, j.val < t → ‖gs (B t) j‖ ≤ bound := by
    intro t
    induction t with
    | zero =>
      intro _
      constructor
      · rw [hstart]
        rfl
      · intro j hj
        omega
    | succ t ih =>
      intro ht
      obtain ⟨hL, hgs⟩ := ih (by omega)
      constructor
      · exact (hlattice t (by omega)).trans hL
      · intro j hj
        by_cases hjt : j.val < t
        · rw [hprefix t (by omega) j hjt]
          exact hgs j hjt
        · have he : j.val = t := by omega
          simpa only [he] using hselected j
  obtain ⟨hL, hgs⟩ := hinv n le_rfl
  exact ⟨hL, fun j => hgs j j.isLt⟩

/-- **Proposition 3.2, proof in Appendix A.4:** "If d ≤ k, use exact SVP on Λ."
"For d ≤ k, exact SVP gives the stronger bound ∥b∗i+1 ∥ ≤ λn (Γ)."
"Later operations preserve each
selected Gram–Schmidt vector, proving the geometric conclusion of Proposition 3.2."
For geometric existence alone, exact shortest vectors can be chosen in every
projected rank. This yields the stronger HKZ bound without claiming the paper's
running time or replacing the ALNS20 branch of the implemented program. -/
theorem exists_basis_short_gs {n : ℕ} (B0 : Matrix (Fin n) (Fin n) ℚ)
    (hB0 : B0.det ≠ 0) :
    ∃ B : Matrix (Fin n) (Fin n) ℚ,
      SameLattice B B0 ∧ ∀ j, ‖gs B j‖ ≤ lambdaN B0 := by
  have hpartial : ∀ i : ℕ, i ≤ n →
      ∃ B : Matrix (Fin n) (Fin n) ℚ,
        SameLattice B B0 ∧ ∀ j : Fin n, j.val < i → ‖gs B j‖ ≤ lambdaN B0 := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨B0, rfl, fun j hj => by omega⟩
    | succ i ih =>
      intro hi
      obtain ⟨before, hlat, hgs⟩ := ih (by omega)
      have hbefore := det_ne_zero_of_sameLattice hlat hB0
      let j : Fin n := ⟨i, by omega⟩
      obtain ⟨v, hv⟩ := exists_isShortest (remainingBasis before j)
        (by dsimp [j]; omega) (fullColRank_remainingBasis before hbefore j)
      obtain ⟨after, hsame, hp, hselected⟩ :=
        exists_primitive_lift before hbefore j v hv.1 hv.2.1
      have hbound : ‖gs after j‖ ≤ lambdaN B0 := by
        apply hselected.trans
        rw [isShortest_norm_eq_lambda1 hv]
        have hm := lambda1_remainingBasis_le_lambdaN before hbefore j
        rwa [lambdaN_eq_of_sameLattice hlat] at hm
      refine ⟨after, hsame.trans hlat, ?_⟩
      intro q hq
      by_cases hqi : q.val < i
      · rw [gs_eq_of_prefix_fixed hp q hqi]
        exact hgs q hqi
      · have heq : q = j := Fin.ext (by dsimp [j]; omega)
        simpa only [heq] using hbound
  obtain ⟨B, hlat, hgs⟩ := hpartial n le_rfl
  exact ⟨B, hlat, fun j => hgs j j.isLt⟩

end CvprFasterSVP.GDD26.A4Math
