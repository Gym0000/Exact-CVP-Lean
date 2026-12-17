import ExactCVP.ReleaseDriver
import ExactCVP.ReleaseFlagBound
import ExactCVP.ReleaseNetBounds
import ExactCVP.ReleaseSvcRate
import ExactCVP.ReleaseWarmTargets
import ExactCVP.ReleaseInputBoundsPrefix
import ExactCVP.ReleaseInputBoundsPlaced
import ExactCVP.ReleaseInputBoundsBoundary

/-!
# Original-input bounds before recursive CVP table construction

* `of_support` gives the complete `Bounds` record for a supported output.
  `uniform` exposes the main numerical conclusions without record projections.
* `prefix_history`, `prefix_request` and `all_histories` cover intermediate
  states and ordered batches, including failed trials and losing replies.
* `BeforeTables.pair` supplies the three table inputs of a filtered pair.
  Their projection and spine invariants apply before sampling any table.
* `Movement.issued` and `Movement.moving` cover the actual shared net.
  `clock_rate` and `greedyPrice_rate` price varying ranks and wire lengths.
* `History.service_prices` and `serviceBudget_rate` bound the sum of the
  decoded service charges in both phases. The rest of the host is separate.
* `History.placed` and `BeforeTables.placed_targets` specialize the existing
  returning decoder and warm target loop to these original-input bounds.
* `driver_support` recovers the preprocessing witness on either driver branch.

The only public size is L = (Spec.cvpBits B t).length. The common budget is
2^40 * (4 * (L + 1))^41. It bounds lengths and binary widths. The movement
multiplicity and guest time are charged separately.
-/

namespace CVPRelease.InputBounds

open Spec (Basis Coeff cvpBits svpBits answer)
open LinftySVP.Algorithm (Program)
open CVPBase (LLLState)
open CVP.Parameters (Cost Schedule)
open ActualTags (queries tolerance)
open Spine (Fits)

variable {m n : ℕ} {B : Basis m n} {s : LLLState m n} {S Z : Program} {U : Cost}

/-- Executable bound evaluated directly from the public fields. -/
def publicWidth (B : Basis m n) (t : Fin m → ℚ) : ℕ := W (publicLength B t)

theorem publicWidth_eq (B : Basis m n) (t : Fin m → ℚ) :
    publicWidth B t = W (cvpBits B t).length := by rw [publicWidth, publicLength_eq]

theorem W_mono : Monotone W := by
  intro a b h
  rw [W_eq, W_eq]
  gcongr

theorem W_pos (L : ℕ) : 0 < W L := (base_pos L).trans_le (base_le_W L)

/-- One bound on every realized path, scale and tag. The path supplies
the actual adaptive kernels. The scale and tag conclusions are uniform
even over the choices that do not contribute to a success event. -/
theorem uniform (hB : LinearIndependent ℚ B.col) (t : Fin m → ℚ)
    (hs : s ∈ (Greedy.law B (Driver.rounds n) S U).support) :
    let L := (cvpBits B t).length
    let b := W L
    (∃ x ∈ (Greedy.history B (Driver.rounds n) S U n).support,
      Greedy.replay B x n = s ∧ FlagBound.Accepted B (Greedy.changes B x) ∧
      wireQuota B x ≤ b ∧ (∑ i, (x i).length) = n * Driver.rounds n ∧
      n * Driver.rounds n ≤ b ∧
      (∀ k, StateBounds B (Greedy.replay B x k) L k) ∧
      ∀ i : Fin n, let Q := Greedy.query B x i
        (x i).length = Driver.rounds n ∧
        (svpBits Q).length ≤ b ∧ ShortBits.cap (svpBits Q).length ≤ b ∧
        (∀ o ∈ x i, o ∈ (Decode.kernel S (svpBits Q)
          (U (n-i.val) (svpBits Q).length) (n-i.val)).support) ∧
        (∀ z, some z ∈ x i → (answer z).length ≤ b) ∧
        (answer (Greedy.winner B x i)).length ≤ b) ∧
    (∀ i j, Fits b (s.basis i j)) ∧
    (∀ i j, 2 * (s.change i j).natAbs.size + 2 ≤ b) ∧
    (svpBits s.basis).length ≤ b ∧
    (GridSolve.widths s.basis).length ≤ b ∧
    (∀ d e, (GridSolve.positions s.basis d).length * (GridSolve.positions s.basis e).length ≤ b) ∧
    (∀ q ∈ GridSolve.widths s.basis, 0 < q.den ∧ 0 < q ∧ Fits b q ∧
      ∀ c : Schedule, 0 ≤ tolerance c n q ∧ Fits b (tolerance c n q)) ∧
    (∀ i, Fits b (t i)) ∧
    (∀ w i, Fits b ((queries s.basis t w).1 i) ∧ Fits b ((queries s.basis t w).2 i)) ∧
    Tables s.basis t L ∧ Movement s.basis L := by
  have h := of_support hB t hs
  obtain ⟨x, hx, eq, hist⟩ := h.path
  refine ⟨⟨x, hx, eq, hist.accepted, hist.quota, hist.count, hist.calls, hist.states, ?_⟩,
    h.state.basis, h.state.change, h.state.basisLength, h.grid.length, h.grid.pairs, ?_,
    h.targets.direct.fields, ?_, h.tables, h.movement⟩
  · intro i
    have step := hist.steps i
    exact ⟨(hist.realized i).1, step.request.length, step.request.quota, (hist.realized i).2,
      fun z hz => (hist.replies i z hz).1, step.winner⟩
  · intro q hq
    have a := h.grid.scale q hq
    exact ⟨a.denominator, a.positive, a.fits, a.tolerance⟩
  · intro w i
    obtain ⟨l, r⟩ := h.targets.warm w
    exact ⟨l.fields i, r.fields i⟩

/-- The witness is from the driver's actual bind, including on the
small-rank branch and for completely arbitrary observation clocks. -/
theorem driver_support (hB : LinearIndependent ℚ B.col) (t : Fin m → ℚ)
    {c : Schedule} {T : ℕ → ℕ} {z : Coeff n} (hz : z ∈ (Driver.law c S Z U T B t).support) :
    ∃ s ∈ (Greedy.law B (Driver.rounds n) S U).support,
      Bounds B t S U s (cvpBits B t).length ∧
      z ∈ (Services.after RecPlan.fair (Services.oneSVP S U) (Services.oneZWT Z T) c t s).support := by
  rw [Driver.law_bind, PMF.mem_support_bind_iff] at hz
  obtain ⟨s, hs, hafter⟩ := hz
  exact ⟨s, hs, of_support hB t hs, hafter⟩

#print axioms publicWidth
#print axioms publicWidth_eq
#print axioms W_mono
#print axioms W_pos
#print axioms W_polynomial
#print axioms Realized
#print axioms History
#print axioms BeforeTables
#print axioms Bounds
#print axioms of_support
#print axioms prefix_history
#print axioms all_histories
#print axioms BeforeTables.pair
#print axioms BeforeTables.placed_targets
#print axioms History.placed
#print axioms History.service_prices
#print axioms serviceBudget_rate
#print axioms uniform
#print axioms driver_support

end CVPRelease.InputBounds
