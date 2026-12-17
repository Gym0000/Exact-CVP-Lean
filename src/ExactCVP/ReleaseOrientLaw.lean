import ExactCVP.ReleaseOrientProgram

/-!
# The two branches of the search law

For the small product a single nearest pair suffices for certainty.
For a large product the final law is a pushforward of a pair of optional
replies. Either marginal gives a lower bound on the full nearest event.
-/

namespace CVPRelease.Orient

open Spec CVP.Parameters GDD.Prob
open scoped ENNReal

variable {p n : ℕ} {c : Schedule} {B : Basis p n} {t : Fin p → ℚ} {w : Fin n → Bool}
    {xs ys : List (Coeff n)} {Z : LinftySVP.Algorithm.Program} {T : ℕ → ℕ}

/-- Drawing the requested bits one fair coin at a time gives the same
law as the uniform tape source, including requests of length zero. -/
theorem law_fairBits :
    law c B t w xs ys Z T =
      program c B t w xs ys Draw.fairBits (DenseCoeff.interpret n Z T) := by
  have tapes : Draw.fairBits = fun l => CVP.Poisson.uniform (Fin l → Bool) :=
    funext fun l => Draw.fairBits_uniform l
  rw [tapes]
  rfl

/-- The full distribution in the sparse branch, including the empty product. -/
theorem law_sparse (small : xs.length * ys.length * 2 ^ hot c n ≤ 2 ^ n) :
    law c B t w xs ys Z T =
      PMF.pure (CleanList.choose B t (pairSums (ActualTags.bitLift w) xs ys)) :=
  program_sparse B t c w _ _ small

/-- A sparse scan succeeds with certainty as soon as one pair is nearest.
No solver guarantee or restriction on the other pairs is needed. -/
theorem sparse_success (small : xs.length * ys.length * 2 ^ hot c n ≤ 2 ^ n)
    (hit : ∃ x ∈ xs, ∃ y ∈ ys, Nearest B t (x + y + ActualTags.bitLift w)) :
    eventProb (law c B t w xs ys Z T) {z | Nearest B t z} = 1 := by
  obtain ⟨x, hx, y, hy, near⟩ := hit
  have best := (CleanList.choose_correct B t (xs := pairSums (ActualTags.bitLift w) xs ys)
    ⟨_, mem_pairSums.mpr ⟨x, hx, y, hy, rfl⟩, near⟩).1
  rw [law_sparse small, eventProb, PMF.toOuterMeasure_pure_apply,
    Set.mem_ofPred_eq, ite_eq_left best, ENNReal.toReal_one]

local notation "Fwd" => DenseCoeff.law c B t t 0 (ActualTags.bitLift w) xs ys Z T
local notation "Rev" => DenseCoeff.law c B t 0 t (ActualTags.bitLift w) ys xs Z T

/-- Both ordered calls have exactly their own uniform-tape law. In particular
the second is still performed if the first call returns a coefficient. -/
theorem law_dense (dense : 2 ^ n < xs.length * ys.length * 2 ^ hot c n) :
    law c B t w xs ys Z T =
      (Truncate.pairLaw Fwd Rev).map (fun r => combine B t r.1 r.2) := by
  rw [law, program_dense B t c w _ _ dense, Truncate.pairLaw, PMF.map_bind]
  simp only [PMF.map_comp]
  rfl

/-- This comparison bound holds for any coupling of the optional replies.
It counts all nearest coefficients in both marginals. -/
theorem combine_dominates (B : Basis p n) (t : Fin p → ℚ)
    (μ : PMF (Option (Coeff n) × Option (Coeff n))) :
    let hit := {o | ∃ z, o = some z ∧ Nearest B t z}
    max ((μ.map Prod.fst).toOuterMeasure hit) ((μ.map Prod.snd).toOuterMeasure hit) ≤
      (μ.map (fun r => combine B t r.1 r.2)).toOuterMeasure {z | Nearest B t z} := by
  intro hit
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
  apply max_le
  · exact μ.toOuterMeasure.mono fun r hr => (combine_nearest_iff B t r.1 r.2).mpr (.inl hr)
  · exact μ.toOuterMeasure.mono fun r hr => (combine_nearest_iff B t r.1 r.2).mpr (.inr (.inl hr))

/-- An estimate on either order transfers without a factor for guessing
the good order, and without conditioning on any retained records. -/
theorem dense_dominates (dense : 2 ^ n < xs.length * ys.length * 2 ^ hot c n) :
    let hit := {o | ∃ z, o = some z ∧ Nearest B t z}
    max (PMF.toOuterMeasure Fwd hit) (PMF.toOuterMeasure Rev hit) ≤
      (law c B t w xs ys Z T).toOuterMeasure {z | Nearest B t z} := by
  rw [law_dense dense]
  have bound := combine_dominates B t (Truncate.pairLaw Fwd Rev)
  rw [Truncate.pairLaw_fst, Truncate.pairLaw_snd] at bound
  exact bound

#print axioms law_fairBits
#print axioms law_sparse
#print axioms sparse_success
#print axioms law_dense
#print axioms combine_dominates
#print axioms dense_dominates

end CVPRelease.Orient
