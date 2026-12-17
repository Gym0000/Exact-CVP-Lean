import ExactCVP.ReleaseLayerCache
import ExactCVP.ReleaseSpineBudget
import ExactCVP.ReleaseLinkRate
import ExactCVP.ReleaseInputBounds
import ExactCVP.ReleaseHotSetup
import ExactCVP.ReleaseJoinEnvelope
import ExactCVP.ReleaseCachePriceChecks

/-!
# All-path costs of layer reconstruction and the shared descent

* `scalar` bounds the existing prices from sizes alone. The two room
  bounds apply to address differences. `Prices` collects the numerical
  statements with a freely chosen code limit. `after_layer` uses the
  newly returned cache and frontier.
* `layerFee_poly`, `layerRoom_poly`, `spineFee_poly` and `spineRoom_poly`
  give natural polynomial witnesses of degrees at most 9, 2, 16 and 1.
  `rates` substitutes any rate-zero scalar. `actual_rates` and
  `separate_rates` cover the actual prices on varying paths.
* `release` takes the rank and wire length before replay. It permits
  arbitrary greedy tapes and tags, including rejected grid occurrences.
  `replay_prices` also accepts external signed pairs. `logarithmic`
  accepts cursors and code lengths whose values have any fixed rate.
* `layer` accepts dirty high memory. `layer_release` specializes the
  clean-frontier interface. `spine_release` reads both physical seed
  words. `Bill.trace` includes the actual instruction cost at every
  tick. `LayerRun.resident` exposes the new packed and cached instance.
* `hot` handles dirty setup. `positions` recovers the direct and both
  shifted instances at the trial gate. `Trial.cold_prices` and
  `Trial.hot_prices` use actual unreduced selector words. `Trial.descent`
  charges one placed descent which serves both shifted targets.
  `SpineRun.batch` optionally adds a bounded collection of layer calls.
  The prices exclude intervening host work and the traversal itself.

Check the ReleaseCachePrice suffixes in this order, then this file.

Gram, Fields, Scalar, Polynomial, Input, Layer, Spine, Rate, Resident,
Hot, Controller, Trial, Shared, Public, Batch, Boundary, ShiftTest, Checks.
-/

namespace CVPRelease.CachePrice

open CVP.Parameters (Cost HasRate)
open Spec (Basis cvpBits)
open Greedy (Tapes replay)
open ActualTags (queries)
open GramScale (columns rhs)
open CVPBase.Distance (denominator)

variable {m n b : ℕ} {A : Basis m n} {t : Fin m → ℚ} {R H : Cost}

/-- Make the mathematical denominator explicit. The same product occurs
in the cleared columns, target and the last physical cache word. -/
theorem Canonical.denominator (h : Canonical b A t) :
    Instance b (columns A t) (rhs A t) (CVPBase.Distance.denominator A t) A t ∧
    LevelReuse.prepare A t =
      GramRebase.cache (CVPBase.Distance.denominator A t) (columns A t) (rhs A t) := by
  rw [← Twice.inputDen_eq]
  exact ⟨h.data,rfl⟩

/-- All four polynomial budgets at the original indices. R and H are
bounds in bits for the incoming frontier and the host length or PC.
The grid is the literal unreduced array, before any acceptance test.
Each of the two shifted targets has a separate source and cache. -/
theorem release (hr : HasRate R 0) (hh : HasRate H 0) :
    let bound := budget R H
    HasRate bound 0 ∧
    HasRate (fun n L => layerFee (bound n L)) 0 ∧
    HasRate (fun n L => layerRoom (bound n L)) 0 ∧
    HasRate (fun n L => spineFee (bound n L)) 0 ∧
    HasRate (fun n L => spineRoom (bound n L)) 0 ∧
    HasRate (fun n L => cursorBits (bound n L)) 0 ∧
    ∀ m n (B : Basis m n) (t : Fin m → ℚ) (x : Tapes n) (k : ℕ),
      LinearIndependent ℚ B.col →
      let A := (replay B x k).basis
      let L := (cvpBits B t).length
      let b := bound n L
      Instance b (GramRebase.current B t x k) (rhs B t) (Twice.inputDen B t) A t ∧
      Public L A t ∧
      (∀ w, Public L A (queries A t w).1 ∧ Public L A (queries A t w).2) ∧
      ∀ F : ℕ, F.size ≤ R n L → ∀ a ≤ F, H n L ≤ b ∧
        ∀ g ∈ GridRAM.output A,
          let p := GridFilter.fraction g
          let q := GridSolve.decode g
          Seed b p q ∧
          Prices b F a (GramRebase.current B t x k) (rhs B t) (Twice.inputDen B t) A p q ∧
          AllRanks b F a A t p q ∧
          ∀ w, AllRanks b F a A (queries A t w).1 p q ∧
            AllRanks b F a A (queries A t w).2 p q := by
  intro bound
  have hb := budget_rate hr hh
  refine ⟨hb,layerFee_rate hb,layerRoom_rate hb,spineFee_rate hb,spineRoom_rate hb,
    cursorBits_poly.rate hb,?_⟩
  intro m n B t x k full A L b
  have data := original_scale full t x k
  obtain ⟨direct,both⟩ := replay_inputs full t x k
  exact ⟨data.widen ((stage_le L).trans (allowance_le L (R n L) (H n L)).1),direct,both,
    fun _ front _ base => public_prices full t x k front base (H n L)⟩

#print axioms LayerCache.text
#print axioms LayerCache.program
#print axioms SpineRAM.text
#print axioms SpineRAM.program
#print axioms HotSetup.text
#print axioms HotSetup.code
#print axioms layerFee
#print axioms layerRoom
#print axioms spineFee
#print axioms spineRoom
#print axioms rawAt
#print axioms scalar
#print axioms rates
#print axioms actual_rates
#print axioms separate_rates
#print axioms logarithmic
#print axioms Canonical.denominator
#print axioms replay_inputs
#print axioms public_prices
#print axioms release
#print axioms layer
#print axioms layer_release
#print axioms spine
#print axioms spine_release
#print axioms positions
#print axioms Trial.cold_prices
#print axioms Trial.hot_prices
#print axioms Trial.descent
#print axioms SpineRun.batch
#print axioms batch_rates

end CVPRelease.CachePrice
