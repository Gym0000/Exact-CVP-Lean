import ExactCVP.ReleaseNetCall
import ExactCVP.ReleaseLinkRate
import ExactCVP.ReleaseWeakStable
import ExactCVP.ReleaseParameters
import ExactCVP.ReleaseSvcRateLog
import ExactCVP.ReleaseSvcRatePath

/-!
# Uniform rates for the decoded SVP service

* `price_log_bound` separates the logarithmic copy and journal charges.
  `price_rate`, `price_rate_of_bits` and `price_rate_iff` use `Decode.price`
  itself. The rank and length arguments always refer to the original input.
* `selected_price_rate` substitutes a rate-zero length law. For varying
  queries, `queryPrice_rate` uses a finite maximum and `issued` relates it to
  a placed call with the actual guest observation and exact decoded law.
* `regenerated_price_rate` charges the full exponential multiplicity.
  `decoded_service` specializes to the rectangular grid and bounds sums of
  selected prices, allowing a fresh hot net on every warm trial.
* `Served.segment`, `Served.exit` and `Served.suffix` expose resumption,
  physical costs, cleanup, the fixed parser text and the rank check.
  They apply to every supported outcome, including rejection.
* `physical_budget` applies the same rate to a concatenated RAM history
  with explicit host paths on both sides of each optional call.

The solver witness and all maxima are analytical. The installed code is
`Decode.code pc S`, of length `115 + 16 * S.length`. A batch's extra
charges are supplied by the caller. The rate theorems do not implement
query formation, matrix postprocessing, or other surrounding host code.
-/

namespace CVPRelease.SvcRate

open CVP.Parameters
open LinftySVP.Algorithm (Program State WellFormed run)
open Spec (svpBits)

variable {c : CVP.Parameters.Schedule} {ρ δ : ℝ} {b : Limits} {S : Program}

/-- Arbitrary independent fixed exponential rates suffice for placement.
The remaining three controls may be any rate-zero functions. -/
theorem limits_of_rates {x y z : ℝ} (hf : HasRate b.bank x) (hp : HasRate b.src y)
    (hi : HasRate b.pc z) (hr : HasRate b.rounds 0) (hk : HasRate b.confidence 0)
    (hu : HasRate b.host 0) : b.Rates :=
  ⟨LinkRate.addressBits_rate hf, LinkRate.addressBits_rate hp,
    LinkRate.addressBits_rate hi, hr, hk, hu⟩

/-- One fixed solver and one uniform rate guarantee cover all input shapes,
tapes, continuation programs and physical outcomes. Each issued interval is
charged at its own addresses and query length. The code has no clock input. -/
theorem decoded_service (fit : Fits c ρ δ) (hr : 0 ≤ ρ)
    (hs : Spec.ExactSVP S ρ) (hb : b.Rates) :
    let T := Rect.cost hs
    let perCall := queryPrice S T b.bank b.src b.pc gridParameter
    let total := worstTotal c b S T
    HasRate perCall ρ ∧ HasRate total (1 - gamma c) ∧ HasRate total (1 - alpha c) ∧
    ∀ (n L : ℕ) (z : Batch c b n L), z.total S T ≤ total n L ∧
      ∀ i : Fin z.count, z.interval S T i ≤ perCall n L ∧
        ∀ q : NetTape.Call z.rows n,
        NetTape.prepare z.A (Moves.height z.A (Moves.gridExponent z.A)) (z.tape i) = .ask q →
        ∀ (H : Program) (s : State) (out d : ℕ), s.pc = z.pc i →
        Guest.Placed H s.pc (Decode.code s.pc S) →
        Decode.Start (z.bank i) (z.src i) out d n s (svpBits q.query) →
        ∃ μ, Served H S (z.bank i) (z.src i) out d s q T
          (Rect.queryCap T n (gridParameter n L)) (z.interval S T i) μ ∧
          ∀ y ∈ μ.support, z.CallPath H S T i s y.state := by
  intro T perCall total
  have ht : HasRate T ρ := Rect.cost_rate hs
  have all : HasRate total (1 - gamma c) := worstTotal_rate fit hr hb ht S
  have le : 1 - gamma c ≤ 1 - alpha c :=
    sub_le_sub_left (fit.margins.order.1.trans fit.margins.order.2).le _
  refine ⟨queryPrice_rate hr hb.bank hb.src hb.pc gridParameter_rate ht S,
    all, all.raise le, fun n L z => ⟨z.le_worst S T, fun i => ⟨z.interval_le S T i, ?_⟩⟩⟩
  intro q ask H s out d base pl st
  obtain ⟨μ, r⟩ := z.served hs i ask base pl st
  refine ⟨μ, r, fun y hy => ?_⟩
  unfold Batch.CallPath
  rw [ask]
  exact ⟨base, pl, out, d, μ, st, r.execution, y, hy, rfl⟩

/-- A single rate bound covers ticks, elapsed time and peak growth along
each supported history. Every host step belongs to one of the explicitly
charged paths in `Batch.History`. -/
theorem physical_budget (fit : Fits c ρ δ) (hr : 0 ≤ ρ)
    (hs : Spec.ExactSVP S ρ) (hb : b.Rates) :
    let T := Rect.cost hs
    let charge : Cost := fun n L => 2 * worstTotal c b S T n L
    HasRate charge (1 - gamma c) ∧
    ∀ (n L : ℕ) (z : Batch c b n L) (H : Program) (states : Fin (z.count+1) → State),
      WellFormed (states 0) → z.History H S T states →
      let s := states 0
      let t := states (Fin.last z.count)
      ∃ j ≤ charge n L, t ∈ (run H j s).support ∧
        t.time ≤ s.time + charge n L ∧ t.peak ≤ s.peak + charge n L := by
  intro T charge
  refine ⟨LinkRate.scale_rate 2 (worstTotal_rate fit hr hb (Rect.cost_rate hs) S), ?_⟩
  intro n L z H states well history s t
  obtain ⟨j, bound, path, elapsed, peak⟩ := z.history_resources well history
  have le : worstTotal c b S T n L ≤ charge n L := Nat.le_mul_of_pos_left _ (by decide)
  exact ⟨j, bound.trans le, path, elapsed.trans (Nat.add_le_add_left le _), peak⟩

/-- The exponent of the input polynomial is fixed before the arbitrary
real slack, uniformly over the entire batch, even with a different query
length, placement and host cost on every draw. -/
theorem uniform_batches {T : Cost} (fit : Fits c ρ δ) (hr : 0 ≤ ρ) (ht : HasRate T ρ)
    (hb : b.Rates) (S : Program) :
    ∃ k : ℕ, ∀ η : ℝ, 0 < η → ∃ C : ℕ, 0 < C ∧ ∀ n L (z : Batch c b n L),
      (z.total S T : ℝ) ≤ C * expTwo ((1 - gamma c + η) * n) * ((L : ℝ) + 1) ^ k := by
  obtain ⟨k, h⟩ := worstTotal_rate fit hr hb ht S
  refine ⟨k, fun η hη => ?_⟩
  obtain ⟨C, pos, upper⟩ := h η hη
  exact ⟨C, pos, fun n L z => (Nat.cast_le.mpr (z.le_worst S T)).trans (upper n L)⟩

/-- The explicit release schedule works for every nonnegative improving
solver rate and positive triangle saving. Search charges remain separate. -/
theorem scaled_service (hr : 0 ≤ ρ) (hlt : ρ < 1) (hd : 0 < δ)
    (hs : Spec.ExactSVP S ρ) (hb : b.Rates) {g r u : Cost}
    (hg : HasRate g 0) (hrep : HasRate r 0) (hu : HasRate u 0) :
    let c := Schedule.scaled (Schedule.chooseK ρ δ)
    let total := worstTotal c b S (Rect.cost hs)
    Fits c ρ δ ∧ HasRate total (1 - gamma c) ∧
    HasRate (withSpace (fun n L => totalCost c g r u n L + total n L)) (1 - alpha c) := by
  have fit := Schedule.scaled_fits hlt hd
  have all := worstTotal_rate fit hr hb (Rect.cost_rate hs) S
  exact ⟨fit, all, schedule_with_service_rate fit hg hrep hu all⟩

#print axioms Decode.text
#print axioms Decode.code
#print axioms Decode.code_length
#print axioms NetCall.host
#print axioms NetTape.prepare
#print axioms RobustNet.program
#print axioms price_log_bound
#print axioms price_rate
#print axioms price_rate_iff
#print axioms selected_price_rate
#print axioms issued
#print axioms regenerated_price_rate
#print axioms decoded_service
#print axioms physical_budget
#print axioms uniform_batches
#print axioms scaled_service

end CVPRelease.SvcRate
