import ExactCVP.ReleaseListRise
import ExactCVP.ReleaseSpineBudget
import ExactCVP.ReleaseFuelRate
import ExactCVP.ReleaseTrialStock
import ExactCVP.ReleaseInputBounds
import ExactCVP.ReleaseRoundRate
import ExactCVP.ReleaseJoinEnvelope
import ExactCVP.ReleaseRootReturn
import ExactCVP.ReleaseListDataBoundary

/-!
# List requests measured on the original CVP wire

* `family` uses the supported greedy history and the shared movement draw.
  Its `direct` and `hot` methods apply to every occurrence on that path.
* `direct` and `hot` below expose those methods from component equalities.
  `release` gives the whole family with arbitrary addresses and both sides.
* `Bounds` records the schedule, raw words, exact ratios, target wire, cut
  test and original spine certificate. Its inherited movement bounds use
  the actual transmitted length. The correction width is simply `W L`.
* `Bounds.raw` quantifies over the unfiltered original forest. Use
  `Bounds.raw_pair` for the grid presentation or `Bounds.raw_variance` for
  the signed spine seed. `Bounds.empty` exhibits a real empty outcome.

Build the ReleaseListData files with suffixes Raw, Family, Bounds,
Requests, Empty and Boundary in that order, then this entry. All bounds
use the rank and wire length before replay.
-/

namespace CVPRelease.ListData

open CVP.Parameters (Schedule Cost HasRate cold labels table)
open LinftySVP.Algorithm (Program)
open Spec (Basis Coeff cvpBits)
open RootReturn (Data)
open Greedy (Tapes replay)
open ForestInput (moving prefixOf count)
open TrialTable (coldPairs hotPairs)
open ActualTags (queries)
open RecPlan (fair)
open InputBounds (W)
open SpineBudget (coefficients)
open CVPBase.Distance (denominator)

variable {m n L : ℕ} {A : Basis m n} {t : Fin m → ℚ} {x : Tapes n}
    {S : Program} {U : Cost} {c : Schedule} {us raw : List (Coeff n)}
    {D : Data m n} {u v : Grid.Width}

/-- Direct request from an actual retained pair. The four address words
of D do not occur in any premise. -/
theorem direct (main : Regime.main c n = true) (full : LinearIndependent ℚ A.col)
    (hx : x ∈ (Greedy.history A (Driver.rounds n) S U n).support)
    (hu : us ∈ (moving (replay A x n).basis fair (NetCall.service S U) c 4).support)
    (hv : v ∈ coldPairs (replay A x n).basis c)
    (basis : D.A = (replay A x n).basis) (target : D.t = t)
    (moves : D.us = prefixOf (replay A x n).basis (cold c n) 4 us)
    (depth : D.d = cold c n) (allowance : D.a = n - labels c n)
    (num : D.x = v.1) (den : D.y = v.2) (b : D.b = 0) (q : D.q = 1) :
    Bounds c D (cvpBits A t).length :=
  (family main full t hx hu).direct hv basis target moves depth allowance num den b q

/-- Tagged request on either side, with no ordering requirement on u and v.
The cold product and denominator are the actual integers in D. -/
theorem hot (main : Regime.main c n = true) (full : LinearIndependent ℚ A.col)
    (hx : x ∈ (Greedy.history A (Driver.rounds n) S U n).support)
    (hs : us ∈ (moving (replay A x n).basis fair (NetCall.service S U) c 4).support)
    (hu : u ∈ coldPairs (replay A x n).basis c) (hv : v ∈ hotPairs (replay A x n).basis c)
    (w : Fin n → Bool) (basis : D.A = (replay A x n).basis)
    (side : D.t = (queries (replay A x n).basis t w).1 ∨
      D.t = (queries (replay A x n).basis t w).2)
    (moves : D.us = us) (depth : D.d = CVP.Parameters.hot c n) (allowance : D.a = table n)
    (num : D.x = v.1) (den : D.y = v.2)
    (b : D.b = ((labels c n * u.1 : ℕ) : ℤ)) (q : D.q = (u.2 : ℤ)) :
    Bounds c D (cvpBits A t).length :=
  (family main full t hx hs).hot hu hv w basis side moves depth allowance num den b q

/-- True shape and allocation of the original forest, at any base. -/
theorem Bounds.arguments (h : Bounds c D L) (base : ℕ) :
    let g := ListSpine.arguments D base
    g.Valid ∧ SpineBudget.Shape n g ∧ g.l = n ∧ g.d = D.d ∧ g.a = D.a ∧
    g.reps = count n 4 ∧ g.slots = count n 4 * Front.cap D.a D.d (Regime.pad n) ∧
    ∀ raw ∈ (GeneralForest.run fair D.d D.A D.t ((D.x : ℚ) / D.y) D.a (count n 4) 6).support,
      base + (ForestArgs.rowWords raw).length ≤ g.frontier := by
  intro g
  refine ⟨SpineBudget.original_valid h.rank h.spine.allowed,
    SpineBudget.original_shape h.spine.allowed h.allowance.2 base,
    rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro ys mem
  rw [ForestArgs.rowWords_length]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right n (h.raw ys mem).1) base

/-- The common denominator, correction cap and both input arrays for
one supported draw, still in the original length parameter. -/
theorem Bounds.correction_inputs (h : Bounds c D L)
    (mem : raw ∈ (GeneralForest.run fair D.d D.A D.t ((D.x : ℚ) / D.y) D.a
      (count n 4) 6).support) :
    0 < denominator D.A D.t ∧ (denominator D.A D.t).size ≤ W L ∧
    CleanList.cap D.A D.d ((D.x : ℚ) / D.y) ≤ FinishRate.capLimit n L ∧
    CorrBatch.inputWidth raw D.us ≤ max (coefficients n L) (correction n L) := by
  refine ⟨CVPBase.Distance.denominator_pos .., (Twice.denominator_bits ..).trans h.wire,
    (CorrectLength.cap_le D.A h.original.input.basis h.fits D.d).trans ?_, ?_⟩
  · unfold CorrectLength.fuel FinishRate.capLimit
    have hd := (FinishRate.size_self D.d).trans h.depth.2
    have hm := h.rows
    gcongr
  · rw [FinishRate.inputWidth_eq]
    exact max_le_max (h.raw raw mem).2 h.moveWidth

/-- One pair of rate-zero bounds for every input, path and request.
A direct occurrence only needs a cold pair. The nested requests share
the movement table and may choose any tag and any two retained pairs. -/
theorem release :
    HasRate correction 0 ∧ HasRate coefficients 0 ∧
    HasRate (fun n L => max (coefficients n L) (correction n L)) 0 ∧
    ∀ {m n : ℕ} {c : Schedule} {S : Program} {U : Cost}
      {A : Basis m n} (t : Fin m → ℚ) {x : Tapes n} {us : List (Coeff n)},
      Regime.main c n = true → LinearIndependent ℚ A.col →
      x ∈ (Greedy.history A (Driver.rounds n) S U n).support →
      us ∈ (moving (replay A x n).basis fair (NetCall.service S U) c 4).support →
      let B := (replay A x n).basis
      let L := (cvpBits A t).length
      (∀ v ∈ coldPairs B c, ∀ fields matrix target moves,
        Bounds c (⟨B, t, prefixOf B (cold c n) 4 us, fields, matrix, target, moves,
          cold c n, n - labels c n, v.1, v.2, 0, 1⟩ : Data m n) L) ∧
      ∀ u ∈ coldPairs B c, ∀ v ∈ hotPairs B c, ∀ (w : Fin n → Bool) (fields matrix target moves : ℕ),
        let req := fun y : Fin m → ℚ =>
          (⟨B, y, us, fields, matrix, target, moves, CVP.Parameters.hot c n, table n,
            v.1, v.2, (labels c n * u.1 : ℕ), u.2⟩ : Data m n)
        Bounds c (req (queries B t w).1) L ∧ Bounds c (req (queries B t w).2) L := by
  refine ⟨correction_rate, SpineBudget.coefficients_rate,
    FinishRate.max_rate SpineBudget.coefficients_rate correction_rate, ?_⟩
  intro m n c S U A t x us main full hx hs B L
  have f := family main full t hx hs
  constructor
  · intro v hv fields matrix target moves
    exact f.direct hv rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · intro u hu v hv w fields matrix target moves req
    exact ⟨f.hot hu hv w rfl (.inl rfl) rfl rfl rfl rfl rfl rfl rfl,
      f.hot hu hv w rfl (.inr rfl) rfl rfl rfl rfl rfl rfl rfl⟩

-- Computations used in the numerical interface.
#print axioms ListSpine.program
#print axioms GeneralForest.run
#print axioms ForestInput.prefixOf
#print axioms GridSolve.allowed
#print axioms TrialTable.coldPairs
#print axioms TrialTable.hotPairs
#print axioms ActualTags.queries
#print axioms FinishRate.rowWidth
#print axioms SpineBudget.coefficients
#print axioms correction

-- Public proof dependencies.
#print axioms direct
#print axioms hot
#print axioms Bounds.arguments
#print axioms Bounds.correction_inputs
#print axioms release

end CVPRelease.ListData
