import ExactCVP.ReleaseFlagStepReply

/-!
# The updated basis after size reduction

The state carries the matrix sending the new coefficients back to the
original ones. We use the executable descending pass with no column swaps.
Its invariants relative to the raw update require no guest contract.
-/

namespace CVPRelease.FlagStep

open Spec CVPBase CVPBase.Distance RationalChart
open Projector (image squares)
open Tiny (Change push)

variable {m n : ℕ} (A : Basis m n) (i : Fin n) (C : Change (n - i.val))

/-- Carry out the suffix change and the certified size pass, accumulating
both integer matrices in the order in which they act on coefficients. -/
def step (A : Basis m n) (i : Fin n) (C : Change (n - i.val)) : LLLState m n :=
  Tiny.reduceState ⟨update A i C, block i C, 0⟩

theorem step_basis : (step A i C).basis = sizeReduce (update A i C) := by
  rw [step, Tiny.reduceState_eq]
  exact lllReducePass_basis _

theorem step_change :
    (step A i C).change = block i C * (lllReducePass (update A i C)).2 := by
  rw [step, Tiny.reduceState_eq, LLLState.reduce, materializeChange_eq]

theorem pass_det : (lllReducePass A).2.det = 1 := by
  have h (a b : Fin n) (hab : b ≤ a) :
      (lllReducePass A).2 a b = if a = b then 1 else 0 := by
    change (if a = b then (1 : ℤ) else 0) - (sizeReduceData A)[b].2[a] = _
    have hzero : (sizeReduceData A)[b].2[a] = 0 := (sizeReduceData_certificate A b).2.1 a hab
    rw [hzero, sub_zero]
  have upper : (lllReducePass A).2.IsUpperTriangular := by
    intro a b hab
    change b < a at hab
    rw [h a b hab.le, ite_eq_right hab.ne']
  rw [Matrix.det_of_isUpperTriangular upper]
  exact Finset.prod_eq_one fun j _ => by rw [h j j le_rfl, ite_eq_left rfl]

/-- Singular changes are covered as well. The pass has determinant one. -/
theorem step_det : (step A i C).change.det = C.det := by
  rw [step_change, Matrix.det_mul, block_det, pass_det, mul_one]

theorem step_coordinates :
    (step A i C).basis = A * (step A i C).change.map (Int.castRingHom ℚ) := by
  rw [step_basis, step_change, Matrix.map_mul, ← Matrix.mul_assoc, ← update_coordinates,
    ← lllReducePass_basis, lllReducePass_change]

theorem step_point (z : Coeff n) :
    latticeMap (step A i C).basis z = latticeMap A (push (step A i C).change z) :=
  Tiny.point_push (step_coordinates A i C) z

theorem step_score (t : Fin m → ℚ) (z : Coeff n) :
    squared A t (push (step A i C).change z) = squared (step A i C).basis t z :=
  Tiny.squared_push t (step_coordinates A i C) z

theorem step_lattice_le : columnLattice (step A i C).basis ≤ columnLattice A :=
  (columnLattice_le_iff_exists_matrix _ _).mpr ⟨_, step_coordinates A i C⟩

theorem step_sizeReduced : IsSizeReduced (step A i C).basis := by
  rw [step_basis]
  exact isSizeReduced_sizeReduce _

theorem step_gs : Exact.gs (step A i C).basis = Exact.gs (update A i C) := by
  rw [step_basis, gs_sizeReduce]

theorem step_squares : squares (step A i C).basis = squares (update A i C) := by
  rw [step_basis, squares_sizeReduce]

theorem step_partial_iff (k : ℕ) :
    Partial (step A i C).basis k ↔ Partial (update A i C) k := by
  rw [step_basis, partial_sizeReduce_iff]

/-- Uniform guarantees for any supplied matrix, including a zero or singular
one. Prefixes through the cut still agree with the input prefix lattices. -/
theorem step_unconditional :
    let B := update A i C
    let s := step A i C
    s.basis = sizeReduce B ∧ s.basis = A * s.change.map (Int.castRingHom ℚ) ∧
      s.change.det = C.det ∧ IsSizeReduced s.basis ∧
      (LinearIndependent ℚ s.basis.col ↔ LinearIndependent ℚ B.col) ∧
      columnLattice s.basis = columnLattice B ∧
      (∀ k, prefixLattice s.basis k = prefixLattice B k) ∧
      (∀ k ≤ i.val, prefixLattice s.basis k = prefixLattice A k) ∧
      Exact.gs s.basis = Exact.gs B ∧ squares s.basis = squares B ∧
      (∀ j : Fin n, j.val < i.val → squares s.basis j = squares A j) ∧
      (∀ k, Partial s.basis k ↔ Partial B k) := by
  intro B s
  refine ⟨step_basis A i C, step_coordinates A i C, step_det A i C, step_sizeReduced A i C,
    ?_, ?_, ?_, ?_, step_gs A i C, step_squares A i C, ?_, step_partial_iff A i C⟩
  · rw [show s.basis = sizeReduce B from step_basis A i C, linearIndependent_sizeReduce_iff]
  · rw [show s.basis = sizeReduce B from step_basis A i C, columnLattice_sizeReduce]
  · rw [show s.basis = sizeReduce B from step_basis A i C]
    exact prefixLattice_sizeReduce B
  · intro k hk
    rw [show s.basis = sizeReduce B from step_basis A i C, prefixLattice_sizeReduce]
    exact update_prefixLattice A i C hk
  · intro j hj
    exact (congrFun (step_squares A i C) j).trans (update_squares_before A i C j hj)

variable {A i C}

/-- Lattice, independence and original coordinates require only the
determinant condition on the guest matrix. -/
theorem step_represents (hA : LinearIndependent ℚ A.col) (hC : |C.det| = 1) :
    (step A i C).Represents A := by
  have h : LLLState.Represents A ⟨update A i C, block i C, 0⟩ :=
    ⟨update_independent A i C hA hC, update_lattice A i C hC, update_coordinates A i C⟩
  rw [step, Tiny.reduceState_eq]
  exact h.reduce

theorem step_lattice (hC : |C.det| = 1) :
    columnLattice (step A i C).basis = columnLattice A := by
  rw [step_basis, columnLattice_sizeReduce, update_lattice A i C hC]

theorem step_nearest_iff (hC : |C.det| = 1) (t : Fin m → ℚ) (z : Coeff n) :
    Nearest A t (push (step A i C).change z) ↔ Nearest (step A i C).basis t z :=
  Tiny.nearest_push_iff t (step_coordinates A i C) (by rwa [step_det]) z

/-- A wrong SVP answer can still preserve the completed prefix. -/
theorem Partial.step_of_unimodular (h : Partial A i.val) (hC : |C.det| = 1) :
    Partial (step A i C).basis i.val :=
  (step_partial_iff A i C _).mpr (h.update hC)

theorem Success.step_advance (hs : Success A i C) (h : Partial A i.val) :
    Partial (step A i C).basis (i.val + 1) :=
  (step_partial_iff A i C _).mpr (hs.advance h)

/-- Size reduction retains the exact minimum at the new cut as well. -/
theorem Success.step_minimal (hs : Success A i C) (y : Coeff (n - i.val)) (hy : y ≠ 0) :
    squares (step A i C).basis i ≤ squared (image (step A i C).basis i.val) 0 y := by
  obtain ⟨v, hv, g, hg, he⟩ := hs.reply
  rw [step_squares, step_basis]
  obtain ⟨w, hw, eq⟩ := nonzero_representative (image_lattice_sizeReduce (update A i C) i.val) hy
  rw [← squared_eq_of_point_eq eq]
  exact pivot_minimal hs.unimodular hv hg he w hw

/-- One complete step with the solver reply, multiplier, and completion
as independent inputs. Both bases and the coefficient map are explicit. -/
theorem step_spec {v : Coeff (n - i.val)} {g : ℤ}
    (hA : LinearIndependent ℚ A.col) (h : Partial A i.val) (hC : |C.det| = 1)
    (hv : Shortest (image A i.val) v) (hg : 0 < g) (he : v = g • C.col (first i)) :
    let B := update A i C
    let s := step A i C
    LinearIndependent ℚ B.col ∧ columnLattice B = columnLattice A ∧
      B = A * (block i C).map (Int.castRingHom ℚ) ∧
      Partial B i.val ∧ Partial B (i.val + 1) ∧
      s.basis = sizeReduce B ∧ s.Represents A ∧ |s.change.det| = 1 ∧
      IsSizeReduced s.basis ∧ squares s.basis = squares B ∧
      Exact.gs s.basis i = latticeMap (image A i.val) v ∧
      squares s.basis i = squared (image A i.val) 0 v ∧
      (∀ y : Coeff (n - i.val), y ≠ 0 →
        squares s.basis i ≤ squared (image s.basis i.val) 0 y) ∧
      Partial s.basis (i.val + 1) := by
  intro B s
  have hs : Success A i C := ⟨hC, v, hv, g, hg, he⟩
  have hr := step_represents hA hC
  exact ⟨update_independent A i C hA hC, update_lattice A i C hC, update_coordinates A i C,
    h.update hC, hs.advance h, step_basis A i C, hr, hr.unimodular hA, step_sizeReduced A i C,
    step_squares A i C, (congrFun (step_gs A i C) i).trans (update_gs_reply hA hv hg he),
    (congrFun (step_squares A i C) i).trans (update_score_reply hv hg he),
    hs.step_minimal, hs.step_advance h⟩

#print axioms step

end CVPRelease.FlagStep
