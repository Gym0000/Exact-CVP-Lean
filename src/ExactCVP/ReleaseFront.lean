import ExactCVP.ReleaseOriginalHit
import ExactCVP.ReleaseCoverProb
import ExactCVP.ReleaseGrid
import ExactCVP.ReleaseFrontExecute

/-!
# Original-lattice front end

* `single` removes conditioning on the shear in `TreeHit.original`.
* `many` and `coverage` bound the failure of simultaneous coverage.
* `original` states the increment guarantee on a single finite uniform string.
* `matrix_call` applies the guarantee to the rational correction stage.

The program uses only the coordinate order, integer parameters, the supplied
finite mark sampler and the bits. The input lattice, real widths and target
table are used in its proof.
-/

namespace CVPRelease.Front

open CVP CVP.IntegerAveraging CVP.BinaryFiber CVP.ParityMass CVP.GaussianMass
open CVP.FixedMoves CVP.ListCard GDD.Prob

variable {d m n k w B R u a₀ p : ℕ}

/-- A matrix caller may simply split the original coefficients in the
specified order. It need not compute lattice coordinates from a real vector. -/
def matrixRoots (order : Fin n ≃ Fin (15*d) ⊕ Fin m) (k a₀ w R : ℕ)
    (sample : Sampler d m n B) (x : Bits (totalBits d m n k w B R)) : List (Vec n) :=
  execute (fun z i => z (order.invFun i)) order.toFun k a₀ w R sample x

/-- Count all occurrences before correction, including repeated equal vectors. -/
theorem matrixRoots_length (order : Fin n ≃ Fin (15*d) ⊕ Fin m) (k a₀ w R : ℕ)
    (sample : Sampler d m n B) (x : Bits (totalBits d m n k w B R)) :
    (matrixRoots order k a₀ w R sample x).length ≤ R * 2^(a₀+19*d+4*w) :=
  execute_length _ _ _ _ _ _ _ _

noncomputable section

variable {A : Matrix (Fin p) (Fin n) ℚ} {t : Fin p → ℚ} {q δ : ℚ}

/-- The column isomorphism used to state the sampler's analytic specification. -/
def coordinates (hA : LinearIndependent ℚ A.col) : groupOf A ≃+ Vec n :=
  (Grid.matrix_coords A hA).choose

theorem coordinates_point (hA : LinearIndependent ℚ A.col) (z : Vec n) :
    ((coordinates hA).symm z : Ambient p) = point A z :=
  (Grid.matrix_coords A hA).choose_spec z

/-- The sheared lattice analysis uses exactly the same split as matrixRoots. -/
def layout (hA : LinearIndependent ℚ A.col) (order : Fin n ≃ Fin (15*d) ⊕ Fin m) :
    groupOf A ≃+ ((Fin (15*d) ⊕ Fin m) → ℤ) where
  toFun v i := coordinates hA v (order.symm i)
  invFun z := (coordinates hA).symm fun i => z (order i)
  left_inv v := by simp
  right_inv z := by funext i; simp
  map_add' v y := by funext i; simp

theorem layout_split (hA : LinearIndependent ℚ A.col) (order : Fin n ≃ Fin (15*d) ⊕ Fin m) :
    (fun z => layout hA order ((coordinates hA).symm z)) = fun z i => z (order.invFun i) := by
  funext z i
  change coordinates hA ((coordinates hA).symm z) (order.symm i) = _
  rw [AddEquiv.apply_symm_apply]
  rfl

/-- The full finite experiment for a rational input. Its output directly
supplies the hits to NetDepth.sandwich. The correction guarantee holds for
every covered move list, with no independence assumption on that list. -/
theorem matrix_call (hA : LinearIndependent ℚ A.col)
    (order : Fin n ≃ Fin (15*d) ⊕ Fin m) (sample : Sampler d m n B)
    (hq : 0 < q) (hδ : 0 ≤ δ) (tol : (Real.pi / Real.log 2) * (δ:ℝ) ≤ d*(q:ℝ))
    (reps : 32*(min n (a₀+18*d)+u) ≤ R)
    (hk : 3 ≤ k) (hw : (2*(k+1)+1)*(k+1)+4 ≤ w) (hd : 8*(k+1+1) ≤ d)
    (width : Grid.Admissible (groupOf A) d (Real.sqrt (q:ℝ)))
    (budget : ratio (groupOf A) (origin t) (Real.sqrt (q:ℝ)) ≤ (2:ℝ)^a₀)
    (prec : Precise (layout hA order) (coordinates hA) (target t) sample width.1 k w) :
    1 - Real.exp (-(u:ℝ)) ≤ eventProb (Poisson.uniform (Bits (totalBits d m n k w B R)))
      {x | let xs := matrixRoots order k a₀ w R sample x
           xs.length ≤ R * 2^(a₀+19*d+4*w) ∧ Ready A t q δ d xs ∧ Correct A t q δ d a₀ xs} := by
  let D : Set (List (Vec n)) :=
    {xs | xs.length ≤ R * cap a₀ d w ∧ Ready A t q δ d xs ∧ Correct A t q δ d a₀ xs}
  have eq := execute_event (layout hA order) (coordinates hA) order k a₀ w R sample D
  rw [layout_split] at eq
  exact (correction (coordinates hA) (layout hA order) order sample hA (coordinates_point hA)
    hq hδ tol reps hk (groups_eq k) hw hd width.2.1 width.2.2 budget prec).trans_eq eq.symm

/-- Taking the full rank as the root exponent removes the mass-budget
hypothesis. The smaller exponent in matrix_call remains available for
calls where a sharper bound is known. -/
theorem matrix_call_rank (hA : LinearIndependent ℚ A.col)
    (order : Fin n ≃ Fin (15*d) ⊕ Fin m) (sample : Sampler d m n B)
    (hq : 0 < q) (hδ : 0 ≤ δ) (tol : (Real.pi / Real.log 2) * (δ:ℝ) ≤ d*(q:ℝ))
    (reps : 32*(n+u) ≤ R)
    (hk : 3 ≤ k) (hw : (2*(k+1)+1)*(k+1)+4 ≤ w) (hd : 8*(k+1+1) ≤ d)
    (width : Grid.Admissible (groupOf A) d (Real.sqrt (q:ℝ)))
    (prec : Precise (layout hA order) (coordinates hA) (target t) sample width.1 k w) :
    1 - Real.exp (-(u:ℝ)) ≤ eventProb (Poisson.uniform (Bits (totalBits d m n k w B R)))
      {x | let xs := matrixRoots order k n w R sample x
           xs.length ≤ R * 2^(n+19*d+4*w) ∧ Ready A t q δ d xs ∧ Correct A t q δ d n xs} := by
  have bound := (Discrete.parity (groupOf A) width.1 (origin t)).2
  rw [Grid.rank_of_coords _ (coordinates hA)] at bound
  exact matrix_call hA order sample hq hδ tol (by rwa [min_eq_left (Nat.le_add_right ..)])
    hk hw hd width bound prec

end
end CVPRelease.Front
