import ExactCVP.ReleaseFlagStepPartial

/-!
# A square change on the remaining columns

The supplied matrix acts on column coefficients, so it multiplies the
rectangular suffix on the right. The executable block matrix also maps
answers in the updated coordinates back to the input coordinates.
-/

namespace CVPRelease.FlagStep

open Spec CVPBase RationalChart ChartBasis
open Projector (image squares)
open Tiny (Change push)

variable {m n : ℕ} (A : Basis m n) (i : Fin n) (C : Change (n - i.val))

private theorem remaining_pos {a b : ℕ} (h : a < b) : 0 < b - a := by
  induction a generalizing b with
  | zero => exact h
  | succ a ih =>
    cases b with
    | zero => exact (Nat.not_lt_zero _ h).elim
    | succ b =>
      rw [Nat.succ_sub_succ_eq_sub]
      exact ih (Nat.lt_of_succ_lt_succ h)

/-- Index zero in the nonempty query. -/
def first (i : Fin n) : Fin (n - i.val) := ⟨0, remaining_pos i.isLt⟩

theorem offset_first : Pick.offset i.val (first i) = i := Fin.ext rfl

/-- The original columns starting at the cut, before any projection. -/
def suffix (A : Basis m n) (i : Fin n) : Basis m (n - i.val) :=
  fun r j => A r (Pick.offset i.val j)

/-- Extend the supplied change to the full coefficient space by identity. -/
def block (i : Fin n) (C : Change (n - i.val)) : Change n :=
  fun r j => concat n
    (fun a : Fin i.val => concat n (fun b => Tiny.unitEntry b a) (fun _ => 0) r)
    (fun b => concat n (fun _ : Fin i.val => 0) (fun a => C a b) r) j

/-- Apply the integer change using the exact rational chart arithmetic. -/
def update (A : Basis m n) (i : Fin n) (C : Change (n - i.val)) : Basis m n :=
  Exact.change A (block i C)

theorem block_prefix (j : Fin n) (hj : j.val < i.val) :
    (block i C).col j = Pi.single j 1 := by
  let a : Fin i.val := ⟨j.val, hj⟩
  have he : (fun b => Tiny.unitEntry b a) = Pi.single a 1 := by
    funext b
    rw [Tiny.unitEntry, Pi.single_apply]
  change (block i C).col (a.castLE i.isLt.le) = Pi.single (a.castLE i.isLt.le) 1
  rw [← concat_single_prefix]
  funext r
  rw [Matrix.col_apply, block, concat_castLE, he]
  rfl

theorem block_suffix (j : Fin (n - i.val)) :
    (block i C).col (Pick.offset i.val j) = concat n (0 : Coeff i.val) (C.col j) := by
  funext r
  change block i C r (suffixIndex i.isLt.le j) = _
  rw [block, concat_suffixIndex]
  rfl

/-- Explicitly identify the four blocks in prefix-then-suffix order. -/
theorem block_split :
    let e : Fin i.val ⊕ Fin (n - i.val) ≃ Fin n :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le i.isLt.le))
    (block i C).submatrix e e = Matrix.fromBlocks 1 0 0 C := by
  intro e
  ext r j
  rcases r with a | a <;> rcases j with b | b
  · change block i C (a.castLE i.isLt.le) (b.castLE i.isLt.le) =
      (1 : Change i.val) a b
    rw [block, concat_castLE, concat_castLE, Tiny.unitEntry, Matrix.one_apply]
  · change block i C (a.castLE i.isLt.le) (suffixIndex i.isLt.le b) = 0
    rw [block, concat_suffixIndex, concat_castLE]
  · change block i C (suffixIndex i.isLt.le a) (b.castLE i.isLt.le) = 0
    rw [block, concat_castLE, concat_suffixIndex]
  · change block i C (suffixIndex i.isLt.le a) (suffixIndex i.isLt.le b) = C a b
    rw [block, concat_suffixIndex, concat_suffixIndex]

theorem block_det : (block i C).det = C.det := by
  let e : Fin i.val ⊕ Fin (n - i.val) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le i.isLt.le))
  rw [← Matrix.det_submatrix_equiv_self e, block_split, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, one_mul]

theorem block_unimodular (hC : |C.det| = 1) : |(block i C).det| = 1 := by
  rwa [block_det]

/-- The exact coefficient conversion in the original chart order. -/
theorem push_block_concat (u : Coeff i.val) (v : Coeff (n - i.val)) :
    push (block i C) (concat n u v) = concat n u (push C v) := by
  let e : Fin i.val ⊕ Fin (n - i.val) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le i.isLt.le))
  have split (w : Coeff (n - i.val)) : concat n u w ∘ e = Sum.elim u w := by
    funext a
    cases a with
    | inl a => exact concat_castLE i.isLt.le u w a
    | inr a => exact concat_suffixIndex i.isLt.le u w a
  have back : Sum.elim u v ∘ e.symm = concat n u v := by
    rw [← split, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  have h := Matrix.submatrix_mulVec_equiv (block i C) (Sum.elim u v) e e
  rw [block_split, back, Matrix.fromBlocks_mulVec, Matrix.one_mulVec,
    Matrix.zero_mulVec, Matrix.zero_mulVec, zero_add, add_zero] at h
  rw [Tiny.push_eq, Tiny.push_eq]
  funext r
  obtain ⟨a, rfl⟩ := e.surjective r
  exact congrFun (h.symm.trans (split (C.mulVec v)).symm) a

theorem update_coordinates : update A i C = A * (block i C).map (Int.castRingHom ℚ) :=
  Exact.change_eq _ _

theorem update_point (z : Coeff n) :
    latticeMap (update A i C) z = latticeMap A (push (block i C) z) :=
  Tiny.point_push (update_coordinates A i C) z

theorem update_prefix (j : Fin n) (hj : j.val < i.val) :
    (update A i C).col j = A.col j := by
  rw [update_coordinates]
  change latticeMap A ((block i C).col j) = _
  rw [block_prefix i C j hj, latticeMap_single, one_smul]

theorem update_suffix_col (j : Fin (n - i.val)) :
    (update A i C).col (Pick.offset i.val j) = suffixLift A i.val (C.col j) := by
  rw [update_coordinates]
  change latticeMap A ((block i C).col (Pick.offset i.val j)) = _
  rw [block_suffix, suffixLift, Projector.point_eq_latticeMap]
  rfl

theorem lift_eq_suffix_point (x : Coeff (n - i.val)) :
    suffixLift A i.val x = latticeMap (suffix A i) x := by
  let e : Fin i.val ⊕ Fin (n - i.val) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le i.isLt.le))
  rw [suffixLift, Projector.point_eq_latticeMap, latticeMap_eq_sum,
    ← e.sum_comp, Fintype.sum_sum_type, latticeMap_eq_sum]
  have left (a : Fin i.val) : e (.inl a) = a.castLE i.isLt.le := rfl
  have right (b : Fin (n - i.val)) : e (.inr b) = suffixIndex i.isLt.le b := rfl
  simp only [left, right, concat_castLE, concat_suffixIndex, zero_smul,
    Finset.sum_const_zero, zero_add]
  rfl

/-- No mixing with the earlier columns, even before projecting the matrix. -/
theorem update_suffix :
    suffix (update A i C) i = suffix A i * C.map (Int.castRingHom ℚ) := by
  apply Matrix.ext_col
  intro j
  change (update A i C).col (Pick.offset i.val j) = latticeMap (suffix A i) (C.col j)
  rw [update_suffix_col, lift_eq_suffix_point]

theorem update_prefixLattice {k : ℕ} (hk : k ≤ i.val) :
    prefixLattice (update A i C) k = prefixLattice A k := by
  have h : k ≤ n := hk.trans i.isLt.le
  rw [← columnLattice_prefixMatrix _ h, ← columnLattice_prefixMatrix _ h]
  apply congrArg columnLattice
  apply Matrix.ext_col
  intro j
  exact update_prefix A i C _ (j.isLt.trans_le hk)

theorem update_projectOff {k : ℕ} (hk : k ≤ i.val) (x : Fin m → ℚ) :
    projectOff (update A i C) k x = projectOff A k x := by
  rw [projectOff_eq, update_prefixLattice A i C hk, projectOff_eq]

theorem update_gs_before (j : Fin n) (hj : j.val < i.val) :
    Exact.gs (update A i C) j = Exact.gs A j := by
  rw [Exact.gs_eq, Exact.gs_eq, rationalGS_eq_projectAway, rationalGS_eq_projectAway,
    update_prefixLattice A i C hj.le, update_prefix A i C j hj]

theorem update_squares_before (j : Fin n) (hj : j.val < i.val) :
    squares (update A i C) j = squares A j := by
  simp only [Projector.squares, update_gs_before A i C j hj]

/-- The new projected matrix is exactly the query times the supplied change. -/
theorem update_image :
    image (update A i C) i.val = image A i.val * C.map (Int.castRingHom ℚ) := by
  apply Matrix.ext_col
  intro j
  rw [Projector.col_image, update_projectOff A i C le_rfl, update_suffix_col,
    ← Projector.point_image, Projector.point_eq_latticeMap]
  rfl

/-- The new pivot is the actual queried combination of projected columns. -/
theorem update_gs :
    Exact.gs (update A i C) i = latticeMap (image A i.val) (C.col (first i)) := by
  rw [Exact.gs_eq, rationalGS_eq_projectAway, ← projectOff_eq,
    update_projectOff A i C le_rfl]
  have he := update_suffix_col A i C (first i)
  rw [offset_first] at he
  rw [he, ← Projector.point_image, Projector.point_eq_latticeMap]

theorem update_lattice (hC : |C.det| = 1) : columnLattice (update A i C) = columnLattice A := by
  rw [update_coordinates]
  exact columnLattice_mul_unimodular _ (block_unimodular i C hC)

theorem update_independent (hA : LinearIndependent ℚ A.col) (hC : |C.det| = 1) :
    LinearIndependent ℚ (update A i C).col :=
  Tiny.change_independent hA (update_coordinates A i C) (block_unimodular i C hC)

variable {A i C}

/-- A unimodular change alone preserves all completed inequalities. -/
theorem Partial.update (h : Partial A i.val) (hC : |C.det| = 1) :
    Partial (update A i C) i.val :=
  h.transfer (update_lattice A i C hC)
    (fun _ hj => update_prefixLattice A i C hj.le) (update_squares_before A i C)

#print axioms first
#print axioms suffix
#print axioms block
#print axioms update

end CVPRelease.FlagStep
