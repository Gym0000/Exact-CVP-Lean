import ExactCVP.ReleaseIntegerReverse
import ExactCVP.ReleaseGaussRAM
import ExactCVP.ReleaseLeaf
import ExactCVP.ReleaseSuffix
import ExactCVP.ReleaseIntegerTableMass
import ExactCVP.ReleaseIntegerTableCost
import ExactCVP.ReleaseIntegerTableBoundary

/-!
# Integer series tables and finite shifted leaves

* `build` materializes the numerators in a `Suffix.Table`. Every positive
  precision uses `Series.coin` on the signed pair in `exponent_eq`. The
  zero-precision convention is characterized by `lookup_zero` and `total_zero`.
* `categorical` gives the storage, random-bit and probability guarantees.
  `status_law` distinguishes exhaustion from a success with the same payload.
* `program` consumes a single flat tape using a prepared table. `sample`
  includes preprocessing. `law`, `program_mass` and `release` describe their
  distributions. `tableGuarantee`, `leaf_tv` and `tv` give the comparison
  with the full ideal law under the retained-score and history hypotheses.
* `execution` starts at the Gaussian coin with the unreduced words in place.
  `row_runs` and `row_execution` also include their computation from the
  original signed fields. The physical time and peak guarantees cover one
  row. The minimum scan, array construction, ticket sampling, reverse reader,
  center evaluation and final lift are reference computations here.

Dependency order after the supplied imports is Arithmetic, Build, Status, TV,
Tape, Leaf, Mass, RAM, Row, Cost, Boundary, then this file.
-/

namespace CVPRelease.IntegerTable

open GDD.Prob GDD.Sampling
open Scalar (Tape)
open IntegerReverse (State)
open ScalarBounds (ratBits tapeBound)

variable {N d a w p : ℕ} {X Y : Type}

/-- A single draw on consecutive fair bits. The decoded values may repeat,
and the fallback can be any row. The internal comparison uses precisely the
unshifted retained law and the original reverse Gaussian kernel. -/
theorem release (v : Fin N → ℚ) (hN : 0 < N) (Q : ℚ) (hQ : 0 < Q) (ha : N ≤ 2^a)
    (hp : 1 ≤ p) (fallback : Fin N) (f : Fin N → X)
    {width : Fin d → ℚ} (positive : ∀ i, 0 < width i) (sizes : ∀ i, ratBits (width i) ≤ w)
    (centers : X → Fin d → State d → ℚ) (assemble : X × State d → Y) :
    let b := a+p+3
    let t := build v hN Q b
    let L := bits t d w p
    let μ := (Draw.fairBits L).map (sample v hN Q a fallback f w p width centers assemble)
    (∀ i, Suffix.lookup t i =
      Series.coin b (exponentNum (v i) (Suffix.minimum v hN) Q)
        (exponentDen (v i) (Suffix.minimum v hN) Q)) ∧
    Suffix.Resources t a p ∧ L ≤ (p+2)*(2*a+p+3) + d*tapeBound w p ∧
    μ = LeafTV.leaf (Suffix.actual t fallback f (p+2))
      (fun y => reversePMF 0 d (IntegerReverse.kernel p width (centers y))) assemble ∧
    tvDist (Suffix.actual t fallback f (p+2)) (Suffix.target v hN Q f) ≤ 1 / 2^p ∧
    (∀ y, tvDist (reverseDraw w p width centers y)
      (reversePMF 0 d (Reverse.idealKernel width (centers y) positive)) ≤ (d : ℝ) / 2^p) ∧
    tvDist μ (LeafTV.leaf (Suffix.target v hN Q f)
      (fun y => reversePMF 0 d (Reverse.idealKernel width (centers y) positive)) assemble) ≤
      1 / 2^p + (d : ℝ) / 2^p := by
  intro b t L μ
  obtain ⟨rows, resources, _, first⟩ := categorical v hN Q hQ ha p fallback f
  unfold μ
  rw [Draw.fairBits_uniform]
  exact ⟨rows, resources, bits_bound v hN Q hQ ha d w p,
    program_law positive sizes hp centers t fallback f assemble, first,
    reverse_tv positive sizes hp centers,
    program_tv positive sizes hp centers v hN Q hQ ha fallback f assemble⟩

-- Executable entry points and the physical text.
#print axioms Series.coin
#print axioms numerator
#print axioms build
#print axioms Suffix.total
#print axioms Suffix.drawIndex
#print axioms drawStatus
#print axioms IntegerReverse.program
#print axioms bits
#print axioms program
#print axioms programStatus
#print axioms sample
#print axioms rowOps
#print axioms rowText

-- Probability, resource and execution guarantees.
#print axioms categorical
#print axioms tvDist_actual_budget
#print axioms status_law
#print axioms program_mass
#print axioms law
#print axioms release
#print axioms tableGuarantee
#print axioms leaf_tv
#print axioms tv
#print axioms execution
#print axioms row_runs
#print axioms row_execution

end CVPRelease.IntegerTable
