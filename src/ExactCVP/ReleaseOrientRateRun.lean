import ExactCVP.ReleaseOrientRateUniform

/-! # One exit distribution for the price, the row and the physical path -/
namespace CVPRelease.OrientRate

open CVP.Parameters (Schedule Cost HasRate Fits gamma)
open LinftySVP.Algorithm (Program State WellFormed run peak_le_initial_plus_twice_elapsed)
open OrientFork (Request Raw read)
open OrientLink (program price limit Return)
open OrientSwitch (High)
open Spec (Coeff)
open CVPRelease.Flow (Exit)
open FlagImage (Stage)
open JoinEnvelope (warmSize)

variable {m n pc L K t g : ℕ} {r : Request m n} {P Z : Program} {s : State}
  {T : ℕ → ℕ} {μ : PMF (Exit (Coeff n))} {c : Schedule} {ρ δ : ℝ} {B A : Cost}

/-- Exactly the physical preconditions of the linked search. -/
structure Entry (r : Request m n) (P Z : Program) (s : State) : Prop where
  raw : Raw r s.mem
  high : High r
  clean : Guest.Clean r.F s.mem
  live : s.halted = false
  placed : Guest.Placed P s.pc (program s.pc Z)

theorem placement (put : Guest.Placed P pc (program pc Z)) :
    pc + (7047+32*Z.length) ≤ P.length := by
  have lt : 7046 + 32*Z.length < (program pc Z).length := by rw [OrientLink.length]; omega
  by_contra! bad
  have eq := put _ lt
  rw [List.getElem?_eq_none (by omega)] at eq
  exact (Nat.not_le.mpr lt) (List.getElem?_eq_none_iff.mp eq.symm)

theorem Entry.site (h : Entry r P Z s) : s.pc.size ≤ P.length.size :=
  Nat.size_le_size ((Nat.le_add_right ..).trans (placement h.placed))

/-- t pays for both elapsed RAM time and fuel. g is an additive cursor
increment. The original clock and observed law use this very same μ. -/
structure Execution (r : Request m n) (P Z : Program) (T : ℕ → ℕ)
    (K : ℕ) (s : State) (t g : ℕ) (μ : PMF (Exit (Coeff n))) : Prop where
  priced : price r P Z K s.pc ≤ t
  space : limit r ≤ r.F + g
  exactRun : Stage P s (price r P Z K s.pc)
    (Orient.law r.c r.B r.t r.w r.xs r.ys Z T) (Return r Z s) μ
  observed : μ.map (fun e => read n e.state.mem) = Orient.law r.c r.B r.t r.w r.xs r.ys Z T

namespace Execution
variable (h : Execution r P Z T K s t g μ)
include h

theorem stage : Stage P s t (Orient.law r.c r.B r.t r.w r.xs r.ys Z T) (Return r Z s) μ :=
  SearchFork.weaken h.exactRun h.priced

theorem resume (N : ℕ) (le : t ≤ N) :
    run P N s = μ.bind (fun e => run P (N-e.ticks) e.state) :=
  h.stage.segment.resume N le

theorem all (e : Exit (Coeff n)) (he : e ∈ μ.support) :
    e.ticks ≤ t ∧ e.state ∈ (run P e.ticks s).support ∧ e.state.time ≤ s.time + t ∧
    r.F ≤ (e.state.mem 225).toNat ∧ (e.state.mem 225).toNat ≤ r.F + g ∧
    (e.state.mem 225).toNat.size ≤ max r.F.size g.size + 1 ∧
    Return r Z s e.value e.state ∧
    (WellFormed s → e.state.peak ≤ s.peak + 2*t) := by
  have path := h.stage.segment.physical e he
  obtain ⟨out,time⟩ := h.stage.post e he
  have ptr := out.high.trans h.space
  refine ⟨h.stage.segment.bounded e he,path,time,out.low,ptr,
    (Nat.size_le_size ptr).trans (WalkFinish.sum_size ..),out,fun wf => ?_⟩
  exact (peak_le_initial_plus_twice_elapsed P _ s _ wf path).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le_iff_le_add'.mpr time)) _)

theorem realize {x : Coeff n} (hit : x ∈ (Orient.law r.c r.B r.t r.w r.xs r.ys Z T).support) :
    ∃ e ∈ μ.support, read n e.state.mem = x := by
  rw [← h.observed] at hit
  exact (PMF.mem_support_map_iff ..).mp hit

end Execution

/-- Actual execution at any placed site. The size bound for the PC
follows from placement, so just the host and cursor widths are supplied. -/
theorem execute (fit : Fits c ρ δ) (calls : Signed.Calls Z T)
    (rate : ∀ N : ℕ, 2 ≤ N → (T N : ℝ) ≤ K * (N : ℝ) ^ (3 - δ))
    (eq : r.c = c) (h : Inputs r (B n L) (warmSize c n L))
    (host : P.length.size ≤ A n L) (cursor : r.F.size ≤ A n L) (entry : Entry r P Z s) :
    ∃ μ, Execution r P Z T K s (fee c Z K B A n L) (G c B n L) μ := by
  obtain ⟨ν,stage,obs⟩ := OrientLink.search (r:=r) (by rw [eq]; exact fit) calls rate
    entry.raw entry.high entry.clean entry.live entry.placed
  exact ⟨ν,price_le Z K eq ⟨h,entry.site.trans host,host,cursor⟩,h.space,stage,obs⟩

/-- One clock for the guest, then one pair of resource functions for
each pair of rate-zero caller bounds. -/
theorem linked (fit : Fits c ρ δ) (tri : Spec.Triangle Z δ) :
    ∃ (T : ℕ → ℕ) (K : ℕ), 0 < K ∧ Signed.Calls Z T ∧
    (∀ N : ℕ, 2 ≤ N → (T N : ℝ) ≤ K * (N : ℝ) ^ (3 - δ)) ∧
    ∀ (B A : Cost), HasRate B 0 → HasRate A 0 →
      HasRate (fee c Z K B A) (1-gamma c) ∧ HasRate (fun n L => (G c B n L).size) 0 ∧
      ∀ n L m (r : Request m n) (P : Program) (s : State), r.c = c →
        Inputs r (B n L) (warmSize c n L) → P.length.size ≤ A n L → r.F.size ≤ A n L →
        Entry r P Z s → ∃ μ, Execution r P Z T K s (fee c Z K B A n L) (G c B n L) μ := by
  obtain ⟨T,K,pos,rate,calls⟩ := Signed.calls_of_triangle Z tri
  exact ⟨T,K,pos,calls,rate,fun _ _ hb ha => ⟨fee_rate fit Z K hb ha,G_size_rate fit hb,
    fun _ _ _ _ _ _ eq h host ptr entry => execute fit calls rate eq h host ptr entry⟩⟩

#print axioms OrientLink.program
#print axioms placement
#print axioms Entry.site
#print axioms Execution.stage
#print axioms Execution.resume
#print axioms Execution.all
#print axioms Execution.realize
#print axioms execute
#print axioms linked
end CVPRelease.OrientRate
