import ExactCVP.ReleaseTinyInverse

/-!
# Reusing an arbitrary adjacent basis

The checked interface takes only two rectangular arrays and a target.
It verifies the two integer inclusions and checks the reduced geometry.
The proof does not require that the supplied basis was produced by LLL.
-/

namespace CVPRelease.Tiny

open Spec CVPBase
open CVP.SmallRank (Adjacent)

variable {m n : ℕ} (B C : Basis m n) (t : Fin m → ℚ)

def checkCoordinates (U : Change n) : Bool :=
  (List.finRange m).all fun i => (List.finRange n).all fun j =>
    let x := sumQ fun k => mulQ (B i k) (integerQ (U k j))
    decide (C i j ≤ x) && decide (x ≤ C i j)

theorem checkCoordinates_iff (U : Change n) :
    checkCoordinates B C U = true ↔ C = B * U.map (Int.castRingHom ℚ) := by
  simp only [checkCoordinates, List.all_eq_true, List.mem_finRange, forall_const, Bool.and_eq_true,
    decide_eq_true_eq, sumQ_eq, mulQ_eq, integerQ_eq, le_antisymm_iff.symm]
  exact Matrix.ext_iff

def changeOK : Bool :=
  independent (table B) && checkCoordinates B C (recover B C) && checkCoordinates C B (recover C B)

theorem changeOK_iff :
    changeOK B C = true ↔ LinearIndependent ℚ B.col ∧ columnLattice C = columnLattice B := by
  rw [changeOK, Bool.and_eq_true, Bool.and_eq_true, independent_iff, checkCoordinates_iff, checkCoordinates_iff]
  constructor
  · rintro ⟨⟨hb,hc⟩,hd⟩
    exact ⟨hb, le_antisymm
      ((columnLattice_le_iff_exists_matrix B C).mpr ⟨_,hc⟩)
      ((columnLattice_le_iff_exists_matrix C B).mpr ⟨_,hd⟩)⟩
  · rintro ⟨hb,same⟩
    obtain ⟨U,hu,e⟩ := (columnLattice_eq_iff_unimodular hb).mp same
    rw [recover_eq hb e, recover_inverse hb e hu]
    exact ⟨⟨hb,e⟩, inverse_coordinates e hu⟩

/-- A caller supplying only the changed columns gets the original coefficients.
An invalid lattice change, dependent input or failed adjacent check returns none. -/
def solveSame : Option (Coeff n) :=
  if changeOK B C then (Request.mk C t (recover B C)).eval else none

theorem solveSame_eq {U : Change n} (hb : LinearIndependent ℚ B.col)
    (same : columnLattice C = columnLattice B) (coord : C = B * U.map (Int.castRingHom ℚ)) :
    solveSame B C t = (Request.mk C t U).eval := by
  rw [solveSame, ite_eq_left ((changeOK_iff B C).mpr ⟨hb,same⟩), recover_eq hb coord]

theorem solveSame_correct (hb : LinearIndependent ℚ B.col)
    (same : columnLattice C = columnLattice B) (adj : Adjacent C) :
    ∃ z, solveSame B C t = some z ∧ Nearest B t z := by
  obtain ⟨U,_,coord⟩ := (columnLattice_eq_iff_unimodular hb).mp same
  rw [solveSame_eq B C t hb same coord]
  exact solve_changed t hb same coord adj

theorem solveSame_spec {z : Coeff n} (hz : solveSame B C t = some z) :
    LinearIndependent ℚ B.col ∧ columnLattice C = columnLattice B ∧
      Adjacent C ∧ Nearest B t z := by
  have ok : changeOK B C = true := by
    by_contra hn
    rw [solveSame, ite_eq_right hn] at hz
    contradiction
  obtain ⟨hb, same⟩ := (changeOK_iff B C).mp ok
  have adj : Adjacent C := by
    by_contra hn
    have bad : checked (table C) ≠ true := fun e => hn ((checked_iff C).mp e).2
    simp only [solveSame, ite_eq_left ok, Request.eval, Request.search, ite_eq_right bad] at hz
    contradiction
  obtain ⟨w, hw, near⟩ := solveSame_correct B C t hb same adj
  rw [hz] at hw
  exact ⟨hb, same, adj, (Option.some.inj hw).symm ▸ near⟩

/-- On the actual computed basis, the external and internal interfaces agree
even when several distinct lattice points are tied. -/
theorem solveSame_lll {s : LLLState m n} (hs : lll B = some s) :
    solveSame B s.basis t = solve B t := by
  obtain ⟨hb,h,_,_⟩ := lll_spec B hs
  rw [solveSame_eq _ _ _ hb h.same h.coordinates, solve, request, reduce_eq, hs]
  rfl

#print axioms solveSame
#print axioms solveSame_correct
#print axioms solveSame_spec
#print axioms solveSame_lll

end CVPRelease.Tiny

