import ExactCVP.ReleaseHKZBlock
import ExactCVP.ReleaseProjector
import ExactCVP.ReleaseTiny
import ExactCVP.ReleasePivotFromSource
import ExactCVP.ReleasePivotRational

/-!
# A computable HKZ pivot in actual suffix order

Use `pivot z` with any suffix length, including `n - j`. The shortened
input is `input z`. Theorems `pivot_eq`, `pivot_apply`, `pivot_row_tail`
and `pivot_col_tail` specify all entries using the host C5 completion.
`gs_bound` works for the zero input as well. The sharper `gs_first`,
`gs_le` and `gs_tail` describe the three parts of the output separately.

`atColumn` fixes preceding coordinates and applies the pivot to the
suffix. For rectangular rational matrices, `update` applies this change
in the original row space. See `image_update` and `squares_bound`.

`machine` and `placed_machine` start with the C5 ports ready.
`machine_from_source` and `placed_from_source` also charge a reverse
scan starting from the original coefficients. The physical output in
both cases is the resident active matrix in C5 order. Use `stored_pivot`
for an individual address or `readPivot` for the complete matrix view.
-/

namespace CVPRelease.Pivot

open CVP.FlagBasis GS LinftySVP.Layered.Main
open LinftySVP.Layered.Main.Impl.ReduceBasis.Completion (magnitude)
open scoped InnerProductSpace

variable {n j : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- Coordinate version with the executable gcd, including its sign. -/
theorem pivot_mul_gcd (z : Fin n → ℤ) (hz : z ≠ 0) :
    0 < Completion.coeffGcd z ∧
      ∀ i, pivot z i ⟨0,dim_pos hz⟩ * Completion.coeffGcd z = z i := by
  rw [Completion.coeffGcd_eq]
  refine ⟨gcd_pos hz,fun i => ?_⟩
  rw [mul_comm]
  exact congrFun (gcd_smul_pivot_col z (dim_pos hz)) i

/-- Simultaneous submatrix equality for the entire active interval. -/
theorem pivot_active (z : Fin n → ℤ) :
    (pivot z).submatrix (Fin.castLE (active_le z)) (Fin.castLE (active_le z)) =
      (C5.completion (input z)).submatrix oldOrder newOrder :=
  Matrix.ext (pivot_apply z)

/-- The complete fixed text contains no random-bit operation. -/
theorem program_coinFree :
    RSA.Machine.Primitives.coinFree (lowered Scan.program) = true := by
  decide +kernel

/-- Full nonzero-suffix specification, with no rank, independence or
unprojected shortness condition on the linear map or input. -/
theorem suffix_spec (z : Fin (n-j) → ℤ) (hz : z ≠ 0)
    (f : (Fin (n-j) → ℝ) →ₗ[ℝ] E) (S : Submodule ℝ E) {R : ℝ}
    (hold : ∀ i, ‖gs S (column f) i‖ ≤ R)
    (short : ‖Sᗮ.starProjection (f (fun i => (z i : ℝ)))‖ ≤ R) :
    0 < active z ∧ active z ≤ n-j ∧ input z ⟨0,active_pos hz⟩ ≠ 0 ∧
    C5.zwidth (input z) ≤ C5.zwidth z ∧ magnitude (input z) = magnitude z ∧
    pivot z = restore (n-j) (C5.completion (input z)) ∧
    IsUnit (pivot z).det ∧ 0 < Finset.univ.gcd z ∧
    Finset.univ.gcd z • (pivot z).col ⟨0,dim_pos hz⟩ = z ∧
    (pivot z).col ⟨0,dim_pos hz⟩ = Completion.primitiveCoeffs z ∧
    lattice (transform f (pivot z)) = lattice f ∧
    ∀ i, ‖gs S (column (transform f (pivot z))) i‖ ≤ R :=
  ⟨active_pos hz, active_le z, input_first hz, zwidth_input_le z, magnitude_input z,
    pivot_eq z, pivot_unit z, gcd_pos hz, gcd_smul_pivot_col z _, pivot_first z hz,
    lattice_pivot f z, gs_bound f z S short hold⟩

section Readout

open LinftySVP.Layered.Main.Impl.ReduceBasis.Completion (Layout Ports requiredWidth stepBound)
open LinftySVP.Layered.Main.Impl.ReduceBasis.Columns (addr Stored)
open RSA.RAM.Lib.Compose (Runs)

/-- Interpret the resident output using the returned registers. This is
a view of the physical memory, with the inactive identity left implicit.
No machine instruction or extra matrix allocation is involved. -/
def readPivot (n : ℕ) (read : ℕ → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  let a := (read 50).toNat
  let base := (read 52).toNat
  restore n (a := a) (fun i k => read (addr base a i.val k.val))

variable {w : Window} {z : Fin n → ℤ} {l : Layout w (active z)}
    {m : LinftySVP.Algorithm.Memory} {p : ℕ}

theorem readPivot_eq (port : Ports l (input z) m)
    (st : Stored m l.mat (C5.completion (input z))) : readPivot n m = pivot z := by
  rw [readPivot, port.rank, port.matrix, Int.toNat_natCast, Int.toNat_natCast, pivot_eq]
  exact congrArg (restore n) (Matrix.ext st)

/-- Starting with the actual source, every GS bound holds on the matrix
decoded from the returned memory itself. The decoding needs only the
original suffix length and memory, with no supplied support cutoff. -/
theorem readPivot_runs (f : (Fin n → ℝ) →ₗ[ℝ] E) (S : Submodule ℝ E) {R : ℝ}
    (h : Scan.Loaded l p m)
    (wide : requiredWidth (active z) (magnitude z) ≤ (w.env 0).width)
    (short : ‖Sᗮ.starProjection (f (fun i => (z i : ℝ)))‖ ≤ R)
    (hold : ∀ i, ‖gs S (column f) i‖ ≤ R) :
    Runs w Scan.program m (14*n+8 + stepBound (active z) (magnitude z).size)
      (Scan.footprint l.vec l.mat (active z)) (fun u =>
        readPivot n u = pivot z ∧ IsUnit (readPivot n u).det ∧
        ∀ i, ‖gs S (column (transform f (readPivot n u))) i‖ ≤ R) := by
  refine (machine_from_source f S h wide short hold).result ?_
  rintro u _ ⟨_,ports,st,_,unit,bound⟩
  rw [readPivot_eq ports st]
  exact ⟨rfl,unit,bound⟩

end Readout

#print axioms active
#print axioms input
#print axioms complete
#print axioms pivot
#print axioms Completion.coeffGcd
#print axioms atColumn
#print axioms update
#print axioms C5Text.code
#print axioms Scan.program
#print axioms readPivot
#print axioms active_eq_succ_iff
#print axioms pivot_eq
#print axioms pivot_active
#print axioms pivot_zero
#print axioms pivot_spec
#print axioms pivot_mul_gcd
#print axioms gs_bound
#print axioms gs_append_bound
#print axioms suffix_spec
#print axioms machine
#print axioms placed_machine
#print axioms program_coinFree
#print axioms machine_from_source
#print axioms placed_from_source
#print axioms readPivot_eq
#print axioms readPivot_runs
#print axioms gs_atColumn
#print axioms gramSchmidt_atColumn
#print axioms squares_bound
#print axioms nearest_update

end CVPRelease.Pivot
