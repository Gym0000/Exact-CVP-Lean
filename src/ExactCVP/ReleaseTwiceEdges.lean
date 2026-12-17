import ExactCVP.ReleaseTwiceTables

/-!
# Edge orientation from the signed blocks to the triangle query

The quadratic term belongs to the first argument of a signed edge. The
third edge thus contributes the V square and runs from V to W. The public
query places that value at an AC address, with its indices reversed.
-/

namespace CVPRelease.Twice

open Spec
open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum

variable {m n u v w T : ℕ}

theorem cyclic_score (x y z : Fin m → ℤ) :
    Split.intEdge x y + Split.intEdge y z + Split.intEdge z x =
      ∑ i, (x i + y i + z i) ^ 2 := by
  simp only [Split.intEdge, ← List.sum_eq_foldr, List.sum_ofFn, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

namespace Tables

variable (R : Tables n u v w) (h : Coeff n) (B : Basis m n)
  {t t₁ t₂ : Fin m → ℚ} (hT : 0 < T)

/-- A padded position uses the same three clamped indices for all edges. -/
theorem edges (t t₁ t₂ : Fin m → ℚ) (g : Split.BlockId u v w T) (i j k : Fin T) :
    let S := R.search h B t t₁ t₂ hT
    let C := prepare B t t₁ t₂
    let p := S.lift g (i,j,k)
    let x := R.wRows C h p.1
    let y := R.zRows C p.2.1
    let z := R.vRows C h p.2.2
    (S.weights g).ab i j = Split.intEdge x y ∧
    (S.weights g).bc j k = Split.intEdge y z ∧
    (S.weights g).ca k i = Split.intEdge z x :=
  ⟨rfl, rfl, rfl⟩

/-- Pointwise equality for the signed objective used by the block solver,
including the replicated suffix of a short block. -/
theorem block_score (place : Placement t t₁ t₂) (e : R.Compatible)
    (g : Split.BlockId u v w T) (p : Coord T) :
    let S := R.search h B t t₁ t₂ hT
    let E := S.weights g
    (original E.ab E.bc E.ca p : ℚ) = (2 * (CVPBase.Distance.denominator B t : ℚ))^2 *
      CVPBase.Distance.squared B t (R.decode h (S.lift g p)) := by
  intro S E
  let C := prepare B t t₁ t₂
  have exactCost : original E.ab E.bc E.ca p = (R.input C h).cost (S.lift g p) := by
    rw [Split.IntInput.cost_eq]
    exact cyclic_score (R.wRows C h (S.lift g p).1) (R.zRows C (S.lift g p).2.1)
      (R.vRows C h (S.lift g p).2.2)
  rw [exactCost, R.cost_squared h B place e]

/-- At every level and for every multiplier, the third physical query
matrix has AC indices. Its hashed value comes from CA, even for padding. -/
theorem query_ac (t t₁ t₂ : Fin m → ℚ) (g : Split.BlockId u v w T)
    (P D r l target : ℕ) (rhs : ℤ) (i k : Fin P) :
    let E := (R.search h B t t₁ t₂ hT).weights g
    let x := encode E.ab E.bc E.ca
    let q := CVP.Checks.AVW.Minimum.input hT x P D r l target rhs
    q.2.2 i k = hashEdges P D r (thirdEdge x l) (duplicate hT k) (duplicate hT i) :=
  rfl

end Tables

#print axioms cyclic_score
#print axioms Tables.edges
#print axioms Tables.block_score
#print axioms Tables.query_ac

end CVPRelease.Twice
