module

public import CvprVendor.GDD26.A4MathBounds

@[expose] public section


/-!
# Attainment of exact SVP for rational rectangular lattices

## Modelling notes

The lattice and exact squared norm are the rational column-matrix model from
`Problem`. Clearing the common positive denominator makes every squared lattice
length a nonnegative integer. The least such positive-vector length is attained
by well ordering of the naturals. This is only a mathematical existence proof;
it imposes no running-time bound and does not assert a uniform word-RAM solver.
-/

noncomputable section
namespace CvprFasterSVP.GDD26.A4Math

/-- **Proposition 3.2, proof in Appendix A.4:** "If d ≤ k, use exact SVP on Λ."
The squared norm of a rational lattice vector, after clearing the matrix's common
positive denominator, is a nonnegative integer. -/
theorem cleared_normSq {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ)
    (z : Fin d → ℤ) :
    ∃ N : ℕ, (N : ℚ) = (denLcm A : ℚ) ^ 2 *
      normSq (A.mulVec (fun i => (z i : ℚ))) := by
  let u : Fin m → ℤ := A.num.mulVec z
  let s : ℤ := ∑ i, u i ^ 2
  refine ⟨s.natAbs, ?_⟩
  have hcast : ((s.natAbs : ℕ) : ℚ) = (s : ℚ) := by
    exact (Int.cast_natCast _).symm.trans (congrArg (fun k : ℤ => (k : ℚ))
      (Int.natAbs_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)))
  rw [hcast]
  have hv : (denLcm A : ℚ) • (A.mulVec (fun i => (z i : ℚ))) =
      fun i => (u i : ℚ) := by
    funext i
    change (denLcm A : ℚ) * (∑ j, A i j * (z j : ℚ)) = _
    rw [Finset.mul_sum]
    dsimp [u, Matrix.mulVec, dotProduct]
    push_cast
    apply Finset.sum_congr rfl
    intro j _
    have he := (div_eq_iff (Nat.cast_ne_zero.mpr A.den_ne_zero)).mp
      (A.num_div_den i j)
    change (denLcm A : ℚ) * (A i j * (z j : ℚ)) = _
    rw [← mul_assoc, show (denLcm A : ℚ) * A i j = (A.num i j : ℚ) by
      simpa [denLcm, mul_comm] using he.symm]
  rw [← normSq_smul, hv]
  dsimp [normSq, s]
  push_cast
  rfl

/-- **Proposition 3.2, proof in Appendix A.4:** "If d ≤ k, use exact SVP on Λ."
Every positive-rank rational lattice has an attained shortest nonzero vector.
This is an existence theorem and makes no claim about the running time of exact SVP. -/
theorem exists_isShortest {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ)
    (hd : 1 ≤ d) (hA : FullColRank A) : ∃ v, IsShortest A v := by
  classical
  let P : ℕ → Prop := fun N => ∃ v ∈ lattice A, v ≠ 0 ∧
    (N : ℚ) = (denLcm A : ℚ) ^ 2 * normSq v
  have hex : ∃ N, P N := by
    let j : Fin d := ⟨0, by omega⟩
    obtain ⟨z, hz⟩ := col_mem_lattice A j
    obtain ⟨N, hN⟩ := cleared_normSq A z
    refine ⟨N, col A j, col_mem_lattice A j, hA.ne_zero j, ?_⟩
    change A.mulVec (fun i => (z i : ℚ)) = col A j at hz
    rwa [hz] at hN
  obtain ⟨v, hv, hv0, hN⟩ := Nat.find_spec hex
  refine ⟨v, hv, hv0, ?_⟩
  intro u hu hu0
  obtain ⟨z, rfl⟩ := hu
  obtain ⟨N, hN'⟩ := cleared_normSq A z
  have hle : Nat.find hex ≤ N := Nat.find_min' hex
    ⟨_, ⟨z, rfl⟩, hu0, hN'⟩
  have hD : 0 < (denLcm A : ℚ) ^ 2 := by
    have : (0 : ℚ) < denLcm A := by exact_mod_cast denLcm_pos A
    positivity
  have hleQ : (Nat.find hex : ℚ) ≤ N := by exact_mod_cast hle
  rw [hN, hN'] at hleQ
  exact (mul_le_mul_iff_right₀ hD).mp hleQ

end CvprFasterSVP.GDD26.A4Math
