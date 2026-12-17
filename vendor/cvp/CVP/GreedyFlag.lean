module

public import CVP.FlagBasis
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# An ordered list of samples determines a simultaneous flag

Greedy selection is specified on the ordered list, with equal norms and
repeated samples allowed. At every real threshold the retained prefix
spans all entries below or at the threshold. A single integral row
transformation then gives the saturated lattice at all such cuts.

These are mathematical statements. The decisions of span membership,
the recovery of integer coefficients, and the row operations must still
be realized on the machine with their bit and time bounds.
-/

@[expose] public section
noncomputable section

namespace CVP.GreedyFlag

open CVP.FlagBasis Module InnerProductSpace
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {xs ys : List E} {n : ℕ}

def directions (xs : List E) : Submodule ℝ E :=
  Submodule.span ℝ {x | x ∈ xs}

/-- Append precisely when this position adds a direction. -/
def retain (acc : List E) (x : E) : List E :=
  if x ∈ directions acc then acc else acc ++ [x]

def select (xs : List E) : List E := xs.foldl retain []

def below (xs : List E) (r : ℝ) : List E := xs.filter fun x => decide (‖x‖ ≤ r)

def rankAt (xs : List E) (r : ℝ) : ℕ := finrank ℝ (directions (below xs r))

private theorem directions_append (as bs : List E) :
    directions (as ++ bs) = directions as ⊔ directions bs := by
  have h : {x | x ∈ as ++ bs} = {x | x ∈ as} ∪ {x | x ∈ bs} := by
    ext
    exact List.mem_append
  rw [directions, h, Submodule.span_union]
  rfl

private theorem directions_snoc (as : List E) (x : E) :
    directions (as ++ [x]) = directions as ⊔ Submodule.span ℝ {x} := by
  rw [directions_append]
  simp [directions]

private theorem directions_retain (as : List E) (x : E) :
    directions (retain as x) = directions (as ++ [x]) := by
  unfold retain
  split
  · rename_i h
    rw [directions_snoc, sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr h)]
  · rfl

private theorem directions_fold (acc xs : List E) :
    directions (xs.foldl retain acc) = directions (acc ++ xs) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, directions_append, directions_retain, ← directions_append]
    simp

theorem directions_select (xs : List E) : directions (select xs) = directions xs := by
  rw [select, directions_fold, List.nil_append]

private theorem fold_sublist (acc xs : List E) :
    (xs.foldl retain acc).Sublist (acc ++ xs) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons]
    apply (ih _).trans
    unfold retain
    split
    · exact (List.Sublist.refl xs).cons x |>.append_left acc
    · simp

theorem select_sublist (xs : List E) : (select xs).Sublist xs := by
  simpa only [select, List.nil_append] using fold_sublist [] xs

private theorem prefix_fold (acc xs : List E) : acc <+: xs.foldl retain acc := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons]
    refine List.IsPrefix.trans ?_ (ih _)
    unfold retain
    split
    · exact ⟨[], by simp⟩
    · exact List.prefix_append _ _

theorem select_prefix (h : xs <+: ys) : select xs <+: select ys := by
  obtain ⟨tail, rfl⟩ := h
  rw [select, select, List.foldl_append]
  exact prefix_fold _ _

omit [InnerProductSpace ℝ E] in
/-- Ties at the threshold are included in their original order. -/
theorem below_prefix (hs : xs.Pairwise fun x y => ‖x‖ ≤ ‖y‖) (r : ℝ) :
    below xs r <+: xs := by
  unfold below
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.pairwise_cons] at hs
    by_cases hx : ‖x‖ ≤ r
    · simpa [hx] using ih hs.2
    · have hnil : xs.filter (fun y => decide (‖y‖ ≤ r)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        exact fun y hy h => hx ((hs.1 y hy).trans (of_decide_eq_true h))
      simp [hx, hnil]

variable [FiniteDimensional ℝ E]

private theorem rank_fold (acc xs : List E) (ha : finrank ℝ (directions acc) = acc.length) :
    finrank ℝ (directions (xs.foldl retain acc)) = (xs.foldl retain acc).length := by
  induction xs generalizing acc with
  | nil => exact ha
  | cons x xs ih =>
    rw [List.foldl_cons]
    apply ih
    by_cases hx : x ∈ directions acc
    · rw [show retain acc x = acc by simp [retain, hx]]
      exact ha
    · rw [show retain acc x = acc ++ [x] by simp [retain, hx],
        directions_snoc, Submodule.finrank_sup_span_singleton hx, ha]
      simp

theorem length_select (xs : List E) : (select xs).length = finrank ℝ (directions xs) := by
  have hempty : directions ([] : List E) = ⊥ := by
    rw [directions, show {x : E | x ∈ ([] : List E)} = ∅ by ext; simp, Submodule.span_empty]
  have hr : finrank ℝ (directions (select xs)) = (select xs).length :=
    rank_fold [] xs (by rw [hempty, finrank_bot, List.length_nil])
  rw [directions_select] at hr
  exact hr.symm

theorem select_independent (xs : List E) : LinearIndependent ℝ (select xs).get := by
  have hs : Set.range (select xs).get = {x | x ∈ select xs} := by
    ext
    exact List.mem_iff_get.symm
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, hs, Set.finrank]
  change (select xs).length = finrank ℝ (directions (select xs))
  rw [directions_select, length_select]

theorem take_select (hs : xs.Pairwise fun x y => ‖x‖ ≤ ‖y‖) (r : ℝ) :
    (select xs).take (rankAt xs r) = select (below xs r) := by
  rw [rankAt, ← length_select]
  exact (List.prefix_iff_eq_take.mp (select_prefix (below_prefix hs r))).symm

theorem threshold_span (hs : xs.Pairwise fun x y => ‖x‖ ≤ ‖y‖) (r : ℝ) :
    directions ((select xs).take (rankAt xs r)) = directions (below xs r) := by
  rw [take_select hs, directions_select]

variable (B : (Fin n → ℝ) →ₗ[ℝ] E)

/-- All sample vectors are lattice points. Including the original columns
ensures that selection spans the full column space, even at rank zero. -/
theorem full_length (hB : Function.Injective B) (hl : ∀ x ∈ xs, x ∈ lattice B)
    (hb : ∀ i, column B i ∈ xs) : (select xs).length = n := by
  have heq : directions xs = LinearMap.range B := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      intro x hx
      obtain ⟨z, hz⟩ := hl x hx
      exact ⟨_, hz⟩
    · have hf : flag B n ≤ directions xs := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨j, _, rfl⟩
        exact Submodule.subset_span (hb j)
      rintro _ ⟨z, rfl⟩
      exact hf ((mem_flag_iff B hB n z).mpr fun i hi => False.elim (i.isLt.not_ge hi))
  rw [length_select, heq, LinearMap.finrank_range_of_inj hB, finrank_pi, Fintype.card_fin]

variable {A U V : Matrix (Fin n) (Fin n) ℤ}

private theorem independent_columns (ha : select xs = List.ofFn (column (transform B A))) :
    LinearIndependent ℝ (column (transform B A)) := by
  have hspan : directions (select xs) =
      Submodule.span ℝ (Set.range (column (transform B A))) := by
    rw [ha, directions]
    congr 1
    ext
    exact List.mem_ofFn
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, Set.finrank, ← hspan,
    directions_select, ← length_select, ha, List.length_ofFn]

/-- A matrix recording exactly the selected columns has nonzero determinant.
This gives the full-rank premise of the row algorithm. -/
theorem selected_det (ha : select xs = List.ofFn (column (transform B A))) : A.det ≠ 0 := by
  let M := (Int.castRingHom ℝ).mapMatrix A
  have lin := independent_columns B ha
  have hcol : column (transform B A) = B ∘ M.col := by
    funext j
    rw [column, transform, LinearMap.comp_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec_single_one]
    rfl
  rw [hcol] at lin
  have unit : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp
    (Matrix.linearIndependent_col_iff_isUnit.mp (LinearIndependent.of_comp B lin))
  intro hz
  apply unit.ne_zero
  rw [show M = (Int.castRingHom ℝ).mapMatrix A from rfl, ← RingHom.map_det, hz, map_zero]

/-- Mathematical existence of the coefficient matrix in the original order.
No integral generation claim is made about its columns. -/
theorem exists_coefficients (hB : Function.Injective B) (hl : ∀ x ∈ xs, x ∈ lattice B)
    (hb : ∀ i, column B i ∈ xs) :
    ∃ A : Matrix (Fin n) (Fin n) ℤ, A.det ≠ 0 ∧
      select xs = List.ofFn (column (transform B A)) := by
  have hn := full_length B hB hl hb
  let f (i : Fin n) := (select xs)[i.val]'(by rw [hn]; exact i.isLt)
  have hf : select xs = List.ofFn f := by
    refine List.ext_getElem (by rw [List.length_ofFn, hn]) fun i _ _ => ?_
    rw [List.getElem_ofFn]
  have hz : ∀ j, ∃ z : Fin n → ℤ, B (fun i => (z i : ℝ)) = f j := by
    intro j
    exact hl _ ((select_sublist xs).subset (List.getElem_mem (by rw [hn]; exact j.isLt)))
  let z (j : Fin n) := Classical.choose (hz j)
  let A : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => z j i
  have hcol : column (transform B A) = f := by
    funext j
    rw [column, transform, LinearMap.comp_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec_single_one]
    exact Classical.choose_spec (hz j)
  have ha : select xs = List.ofFn (column (transform B A)) := by rw [hcol, ← hf]
  exact ⟨A, selected_det B ha, ha⟩

omit [FiniteDimensional ℝ E] in
private theorem mem_take_columns (k : ℕ) (x : E) :
    x ∈ (List.ofFn (column B)).take k ↔ x ∈ column B '' {j | j.val < k} := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, he⟩
    have h : i < min k n := by simpa only [List.length_take, List.length_ofFn] using hi
    rw [List.getElem_take, List.getElem_ofFn] at he
    exact ⟨⟨i, (lt_min_iff.mp h).2⟩, (lt_min_iff.mp h).1, he⟩
  · rintro ⟨j, hj, rfl⟩
    refine ⟨j.val, ?_, ?_⟩
    · rw [List.length_take, List.length_ofFn]
      exact lt_min hj j.isLt
    · rw [List.getElem_take, List.getElem_ofFn]

private theorem selected_flag (hs : xs.Pairwise fun x y => ‖x‖ ≤ ‖y‖)
    (ha : select xs = List.ofFn (column (transform B A))) (r : ℝ) :
    directions (below xs r) = flag (transform B A) (rankAt xs r) := by
  rw [← threshold_span hs r, ha, directions, flag]
  exact congrArg (Submodule.span ℝ) (Set.ext (mem_take_columns _ _))

/-- In particular the next selected direction is strictly above the cut.
This distinguishes a gap in the sequence of directions from a gap merely
in the sequence of input lengths. -/
theorem selected_cut_iff (hs : xs.Pairwise fun x y => ‖x‖ ≤ ‖y‖)
    (ha : select xs = List.ofFn (column (transform B A))) (r : ℝ) (i : Fin n) :
    i.val < rankAt xs r ↔ ‖column (transform B A) i‖ ≤ r := by
  constructor
  · intro hi
    have hmem := (mem_take_columns (transform B A) (rankAt xs r) _).mpr ⟨i, hi, rfl⟩
    rw [← ha, take_select hs] at hmem
    exact of_decide_eq_true (List.mem_filter.mp ((select_sublist _).subset hmem)).2
  · intro hi
    have hmem : column (transform B A) i ∈ select xs := by
      rw [ha]
      exact List.mem_ofFn.mpr ⟨i, rfl⟩
    have hsub : column (transform B A) i ∈ directions (below xs r) :=
      Submodule.subset_span (List.mem_filter.mpr
        ⟨(select_sublist xs).subset hmem, decide_eq_true hi⟩)
    rw [selected_flag B hs ha] at hsub
    by_contra h
    exact (independent_columns B ha).notMem_span_image
      (s := {j : Fin n | j.val < rankAt xs r}) (x := i) h hsub

omit [FiniteDimensional ℝ E] in
/-- Intersecting back with the original lattice preserves the span because
all threshold witnesses are themselves original lattice points. -/
theorem saturated_span (hl : ∀ x ∈ xs, x ∈ lattice B) (r : ℝ) :
    Submodule.span ℝ (lattice B ∩ (directions (below xs r) : Set E)) =
      directions (below xs r) := by
  apply le_antisymm
  · exact Submodule.span_le.mpr Set.inter_subset_right
  · apply Submodule.span_mono
    intro x hx
    exact ⟨hl _ (List.mem_filter.mp hx).1, Submodule.subset_span hx⟩

/-- One row-Hermite witness for all real thresholds. The rank is computed
from the original filtered table. The orthogonal lengths of the resulting
prefix are bounded by the same threshold, including equality. -/
theorem hnf_threshold (hs : xs.Pairwise fun x y => ‖x‖ ≤ ‖y‖)
    (hB : Function.Injective B) (ha : select xs = List.ofFn (column (transform B A)))
    (hUV : U * V = 1) (hVU : V * U = 1)
    (upper : ∀ i j, j < i → (U * A) i j = 0) (diag : ∀ i, (U * A) i i ≠ 0) (r : ℝ) :
    rankAt xs r ≤ n ∧
      directions (below xs r) = flag (transform B V) (rankAt xs r) ∧
      lattice B ∩ (directions (below xs r) : Set E) = integerPrefix (transform B V) (rankAt xs r) ∧
      ∀ i : Fin n, i.val < rankAt xs r →
        ‖gramSchmidt ℝ (column (transform B V)) i‖ ≤ r := by
  have h := row_hnf_flag B hB hUV hVU upper diag
  have hk : rankAt xs r ≤ n := by
    have le := (select_prefix (below_prefix hs r)).length_le
    rw [ha, List.length_ofFn, length_select] at le
    exact le
  have he := selected_flag B hs ha r
  refine ⟨hk, he.trans (h.2.2.1 _).1, ?_, ?_⟩
  · rw [he]
    exact (h.2.2.1 _).2
  · intro i hi
    exact (h.2.2.2 i).trans ((selected_cut_iff B hs ha r i).mp hi)

/-- Reduction to a single row transformation on a nonsingular integral
matrix. The basis witness is chosen before the threshold quantifier. -/
theorem one_row_for_all (hs : xs.Pairwise fun x y => ‖x‖ ≤ ‖y‖)
    (hB : Function.Injective B) (hl : ∀ x ∈ xs, x ∈ lattice B)
    (hb : ∀ i, column B i ∈ xs)
    (row : ∀ A : Matrix (Fin n) (Fin n) ℤ, A.det ≠ 0 →
      ∃ U V : Matrix (Fin n) (Fin n) ℤ, U * V = 1 ∧ (U * A).IsUpperTriangular) :
    ∃ V : Matrix (Fin n) (Fin n) ℤ, Function.Injective (transform B V) ∧
      lattice (transform B V) = lattice B ∧
      ∀ r : ℝ, rankAt xs r ≤ n ∧
        directions (below xs r) = flag (transform B V) (rankAt xs r) ∧
        lattice B ∩ (directions (below xs r) : Set E) = integerPrefix (transform B V) (rankAt xs r) ∧
        ∀ i : Fin n, i.val < rankAt xs r →
          ‖gramSchmidt ℝ (column (transform B V)) i‖ ≤ r := by
  obtain ⟨A, hdet, ha⟩ := exists_coefficients B hB hl hb
  obtain ⟨U, V, huv, upper⟩ := row A hdet
  have hvu : V * U = 1 := mul_eq_one_comm.mp huv
  have hfull : (U * A).det ≠ 0 := by
    intro hz
    have h := Matrix.det_mul V (U * A)
    rw [← mul_assoc, hvu, one_mul, hz, mul_zero] at h
    exact hdet h
  have diag : ∀ i, (U * A) i i ≠ 0 := upper.det_ne_zero_iff.mp hfull
  exact ⟨V, transform_injective B hB huv, lattice_transform B hvu,
    hnf_threshold B hs hB ha huv hvu (fun _ _ hij => upper hij) diag⟩

end CVP.GreedyFlag
