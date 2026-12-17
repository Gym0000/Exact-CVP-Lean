import ExactCVP.ReleaseTinyCounts

/-!
# Recovering both integer matrices

On a point of the lattice, descending nearest-plane reduction recovers
every coefficient exactly, even when the basis is far from reduced.
This provides an executable inverse as well as a way to accept a change
specified just by its columns.
-/

namespace CVPRelease.Tiny

open Spec CVPBase

variable {m n : ℕ} {B C : Basis m n} {U : Change n}

theorem recover_prefix (hb : LinearIndependent ℚ B.col)
    (k : ℕ) (hk : k ≤ n) (z : Coeff n) (hz : ∀ i : Fin n, k ≤ i.val → z i = 0) :
    (reduceByPrefix B k hk (latticeMap B z)).2 = z := by
  induction k generalizing z with
  | zero => exact funext fun i => (hz i (Nat.zero_le _)).symm
  | succ k ih =>
    let i : Fin n := ⟨k,hk⟩
    let w := z - Pi.single i (z i)
    have hw (j : Fin n) (hj : k ≤ j.val) : w j = 0 := by
      by_cases he : j = i
      · subst j
        simp [w]
      · have ne : j.val ≠ k := fun h => he (Fin.ext h)
        simp only [w, Pi.sub_apply, Pi.single_eq_of_ne he, sub_zero, hz j (by omega)]
    have step : latticeMap B z - z i • B.col i = latticeMap B w := by
      rw [show w = _ from rfl, map_sub, latticeMap_single]
    have prev : gsCoordinate B i (latticeMap B w) = 0 := by
      have mem : latticeMap B w - 0 ∈ prefixLattice B i.val := by
        rw [sub_zero]
        exact latticeMap_mem_prefixLattice hw
      rw [gsCoordinate_eq_of_sub_mem B i mem]
      simp [gsCoordinate]
    have he : gsCoordinate B i (latticeMap B z) = (z i : ℚ) := by
      rw [← step, gsCoordinate_sub_zsmul B i _ _
        (((linearIndependent_iff_gsLengthSq_pos B).mp hb i).ne')] at prev
      exact sub_eq_zero.mp prev
    have roundi : round (gsCoordinate B i (latticeMap B z)) = z i := by rw [he, round_intCast]
    rw [reduceByPrefix]
    change (reduceByPrefix B k _ (latticeMap B z -
      round (gsCoordinate B i (latticeMap B z)) • B.col i)).2 +
      Pi.single i (round (gsCoordinate B i (latticeMap B z))) = z
    rw [roundi, step, ih _ w hw]
    exact sub_add_cancel _ _

/-- Recover the integer coordinates of the columns of C relative to B. -/
def recover (B C : Basis m n) : Change n :=
  let g := table B
  let cols := List.ofFn fun (j : Fin n) => (reducePrefix B g n (Nat.le_refl _) (col C j)).2
  fun i j => lookup (fun _ => 0) j.val cols i

theorem recover_eq (hb : LinearIndependent ℚ B.col)
    (coord : C = B * U.map (Int.castRingHom ℚ)) : recover B C = U := by
  ext i j
  have e : col C j = latticeMap B (U.col j) := by rw [coord]; rfl
  simp only [recover, lookup_ofFn, reducePrefix_eq, e,
    recover_prefix hb _ _ (U.col j) (fun l hl => (l.isLt.not_ge hl).elim)]
  rfl

theorem inverse_coordinates (coord : C = B * U.map (Int.castRingHom ℚ)) (hu : |U.det| = 1) :
    B = C * U⁻¹.map (Int.castRingHom ℚ) := by
  rw [coord, Matrix.mul_assoc, ← Matrix.map_mul,
    Matrix.mul_nonsing_inv U (Int.isUnit_iff_abs_eq.mpr hu),
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]

theorem recover_inverse (hb : LinearIndependent ℚ B.col)
    (coord : C = B * U.map (Int.castRingHom ℚ)) (hu : |U.det| = 1) :
    recover C B = U⁻¹ :=
  recover_eq (change_independent hb coord hu) (inverse_coordinates coord hu)

/-- The executable matrices computed in both directions agree with the
full state and its inverse over the integers. -/
theorem lll_inverse {s : LLLState m n} (hs : lll B = some s) :
    recover B s.basis = s.change ∧ recover s.basis B = s.change⁻¹ ∧
    (∀ z, push s.change (push (recover s.basis B) z) = z) ∧
    (∀ z, push (recover s.basis B) (push s.change z) = z) := by
  obtain ⟨hb, h, hu, _⟩ := lll_spec B hs
  rw [recover_eq hb h.coordinates, recover_inverse hb h.coordinates hu]
  exact ⟨rfl, rfl, push_inverse hu, inverse_push hu⟩

#print axioms recover
#print axioms lll_inverse

end CVPRelease.Tiny

