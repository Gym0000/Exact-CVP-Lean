import ExactCVP.ReleaseRoundRateTime

/-!
# From the price inequalities to a live return in the original host

The exact and uniform statements use the same distribution. The common
bound controls ticks and RAM time. The machine peak estimate follows
from the actual run at the exit tick and the incoming well-formedness.
-/
namespace CVPRelease.RoundRate

open LinftySVP.Algorithm (State Program WellFormed run space peak_le_initial_plus_twice_elapsed)
open CVP.Parameters (Schedule Cost HasRate Fits alpha beta)
open RoundImage (Core Branches program costAll)
open Spec (Basis Coeff cvpBits)
open FlagImage (Stage)
open Greedy (Tapes replay)

variable {m n L d pc F G D H : ℕ} {r : Core m n} {c : Schedule} {p : Limits}
    {b : Branches} {P S : Program} {s : State} {U : Cost}
    {A : Basis m n} {t : Fin m → ℚ} {x : Tapes n} {X : ℕ}

/-- Widen just the destination address bound. The same change table,
selected row and live return state witness the new postcondition. -/
theorem reached_mono {change : Tiny.Change n} {v : Coeff n}
    (h : SearchFork.reached pc L F change v s) (le : F ≤ G) :
    SearchFork.reached pc L G change v s := by
  obtain ⟨whereAt, live, well, u, src, dst, hu, hs, high, low, w, words⟩ := h
  exact ⟨whereAt, live, well, u, src, dst, hu, hs, high, low, w.trans le, words⟩

theorem stage_mono {change : Tiny.Change n} {law : PMF (Coeff n)}
    {μ : PMF (Flow.Exit (Coeff n))} {k k' : ℕ}
    (h : Stage P s k law (SearchFork.reached pc L F change) μ)
    (time : k ≤ k') (width : F ≤ G) :
    Stage P s k' law (SearchFork.reached pc L G change) μ := by
  refine ⟨h.segment.weaken time, h.law, ?_⟩
  intro z hz
  obtain ⟨out, elapsed⟩ := h.post z hz
  exact ⟨reached_mono out width, elapsed.trans (Nat.add_le_add_left time _)⟩

/-- The exact charge is a budget for this specific table. In the second
stage neither the address bound nor the price depends on its contents. -/
structure Return (P : Program) (s : State) (r : Core m n) (b : Branches) (pc D H : ℕ)
    (time bits : ℕ) (μ : PMF (Flow.Exit (Coeff n))) : Prop where
  exactStage : Stage P s (costAll (reserve r) b pc D H) (RoundImage.law r)
    (SearchFork.reached (pc + (program b pc).length) r.inputLength (reserve r).top.size r.change) μ
  common : Stage P s time (RoundImage.law r)
    (SearchFork.reached (pc + (program b pc).length) r.inputLength bits r.change) μ
  observed : ∀ z ∈ μ.support,
    z.state ∈ (run P z.ticks s).support ∧ z.ticks ≤ time ∧ z.state.time ≤ s.time + time ∧
    z.state.peak ≤ s.peak + 2*time ∧ space z.state.mem ≤ s.peak + 2*time ∧
    (z.state.mem 204).toNat.size ≤ bits

/-- The continuation starts at the real exit tick on each path. -/
theorem Return.resume {time bits : ℕ} {μ : PMF (Flow.Exit (Coeff n))}
    (h : Return P s r b pc D H time bits μ) (k : ℕ) (hk : time ≤ k) :
    run P k s = μ.bind (fun z => run P (k-z.ticks) z.state) :=
  h.common.segment.resume k hk

theorem return_of_stage {μ : PMF (Flow.Exit (Coeff n))}
    (h : Prices c p r b pc L D H) (well : WellFormed s)
    (stage : Stage P s (costAll (reserve r) b pc D H) (RoundImage.law r)
      (SearchFork.reached (pc + (program b pc).length) r.inputLength
        (reserve r).top.size r.change) μ) :
    Return P s r b pc D H (price c p b pc n L) (topBits c p n L) μ := by
  have common := stage_mono stage h.time h.top
  refine ⟨stage, common, ?_⟩
  intro z hz
  have path := common.segment.physical z hz
  obtain ⟨⟨_,out⟩, elapsed⟩ := common.post z hz
  have peak := peak_le_initial_plus_twice_elapsed P _ _ _ well path
  have mem : space z.state.mem ≤ z.state.peak := out.well
  obtain ⟨_,_,dst,_,_,_,_,bound,_,_,_,_,ptr,_⟩ := out.place
  refine ⟨path, common.segment.bounded z hz, elapsed, by omega, by omega, ?_⟩
  rw [ptr, Int.toNat_natCast]
  exact bound

/-- No premises on the final clock, the endpoint, or any intermediate
frontier are needed. The branch contract is for the reserved core. -/
theorem handoff (counts : Counts c r L) (size : Sized p r L)
    (hd : D ≤ p.direct n L) (hh : H ≤ p.trial n L)
    (entry : RoundImage.Start (reserve r) pc s)
    (site : Guest.Placed P pc (program b pc))
    (out : TurnTable.Result r.refs.X r.refs.xs.length r.refs.Y r.refs.ys.length
      r.refs.N d r.source)
    (calls : RoundImage.Calls P (reserve r) b pc D H) :
    ∃ μ, Return P s r b pc D H (price c p b pc n L) (topBits c p n L) μ := by
  obtain ⟨μ, stage⟩ := RoundImage.handoff entry site out calls
  exact ⟨μ, return_of_stage (prices counts size b pc hd hh) entry.well stage⟩

/-- Read the counts from the matching array ports at a supported replay.
The source memory is exactly the entry memory. The two branch costs
can be smaller than their uniform allowances. -/
theorem from_arrays (full : LinearIndependent ℚ A.col)
    (history : x ∈ (Greedy.history A (Driver.rounds n) S U n).support)
    (arrays : TrialTable.Arrays (replay A x n).basis c X r.source)
    (out : TurnTable.Result r.refs.X r.refs.xs.length r.refs.Y r.refs.ys.length
      r.refs.N d r.source)
    (size : Sized p r (cvpBits A t).length)
    (hd : D ≤ p.direct n (cvpBits A t).length) (hh : H ≤ p.trial n (cvpBits A t).length)
    (base : RoundImage.Base r) (here : s.pc = pc)
    (live : s.halted = false) (well : WellFormed s) (source : s.mem = r.source)
    (high : 265 ≤ d) (free : s.mem 212 = (r.floor : ℤ)) (clean : Guest.Clean r.floor s.mem)
    (site : Guest.Placed P pc (program b pc))
    (calls : RoundImage.Calls P (reserve r) b pc D H) :
    let L := (cvpBits A t).length
    RoundImage.Start (reserve r) pc s ∧ Prices c p r b pc L D H ∧
      ∃ μ, Return P s r b pc D H (price c p b pc n L) (topBits c p n L) μ := by
  have counts := supported_counts full history arrays out t
  have entry := start base here live well source out high free clean
  exact ⟨entry, prices counts size b pc hd hh, handoff counts size hd hh entry site out calls⟩

/-- Exact prices and growth along the order read from the given RAM.
The final inspection and handback occur outside the per-request sum. -/
theorem readback (r : Core m n) (b : Branches) (pc D H : ℕ)
    (out : TurnTable.Result r.refs.X r.refs.xs.length r.refs.Y r.refs.ys.length
      r.refs.N d r.source) :
    let rs := TurnTable.read r.source
    let q := reserve r
    rs = r.script ∧
    RoundImage.actions q = rs.map (RoundImage.draw q) ∧
    q.top = r.floor + (rs.map (TrialFold.fee r.growth)).sum ∧
    costAll q b pc D H =
      27 + ((rs.map (TrialFold.fee (RoundImage.fees q b pc D H))).sum +
        RoundImage.finishFee q b pc) := by
  intro rs q
  have eq : rs = r.script := out.read_eq
  refine ⟨eq, rfl, ?_, ?_⟩
  · rw [eq]
    rfl
  · rw [eq]
    exact costAll_script q b pc D H

end CVPRelease.RoundRate
