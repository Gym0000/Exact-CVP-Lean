import ExactCVP.ReleaseOrientRateRun

/-! # Observation at a common fuel and the conditional success guarantee -/
namespace CVPRelease.OrientRate

open CVP.Parameters (Cost Schedule Fits HasRate gamma hot cold table)
open LinftySVP.Algorithm (Program State run run_add run_one run_halted step)
open OrientFork (Request read)
open CVPRelease.Flow (Exit)
open Spec (Coeff Nearest)
open JoinEnvelope (warmSize)

variable {m n K L t g N : ℕ} {r : Request m n} {P Z : Program} {s : State}
  {T : ℕ → ℕ} {μ : PMF (Exit (Coeff n))} {c : Schedule} {ρ δ : ℝ} {B A : Cost}

def observation (c : Schedule) (Z : Program) (K : ℕ) (B A : Cost) : Cost :=
  fun n L => fee c Z K B A n L + 1

theorem observation_rate (fit : Fits c ρ δ) (Z : Program) (K : ℕ)
    (hb : HasRate B 0) (ha : HasRate A 0) :
    HasRate (observation c Z K B A) (1-gamma c) :=
  LinkRate.succ_rate (by linarith only [fit.gamma_bounds.2]) (fee_rate fit Z K hb ha)

def stopped {α : Type} (e : Exit α) : State := {e.state with halted := true}

/-- Only a terminal placement needs the extra fetch. At an internal
placement use Execution.resume and keep the continuation. -/
theorem Execution.fallthrough (h : Execution r P Z T K s t g μ)
    (last : P[s.pc + (7047+32*Z.length)]? = none) (hn : t < N) :
    run P N s = μ.map stopped := by
  rw [h.resume N hn.le,PMF.map]
  apply Flow.bind_on
  intro e he
  have out := (h.stage.post e he).1
  have fetch : P[e.state.pc]? = none := by rw [out.pc,last]
  have one : run P 1 e.state = PMF.pure (stopped e) := by
    rw [run_one]
    simp only [step,FasterSVP.RAM.step,out.live,Bool.false_eq_true,↓reduceIte,fetch,stopped]
  have := h.stage.segment.bounded e he
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (show 1 ≤ N-e.ticks by omega)
  rw [hi,run_add,one,PMF.pure_bind,run_halted P i _ rfl]
  rfl

/-- The row read out of the actual host distribution has the search
law at every sufficient common fuel. All terminal states are paid. -/
theorem Execution.at_end (h : Execution r P Z T K s t g μ)
    (last : P[s.pc + (7047+32*Z.length)]? = none) (hn : t < N) :
    (run P N s).map (fun y => read n y.mem) = Orient.law r.c r.B r.t r.w r.xs r.ys Z T ∧
    ∀ y ∈ (run P N s).support, y.halted = true ∧ y.time ≤ s.time+t ∧
      r.F ≤ (y.mem 225).toNat ∧ (y.mem 225).toNat ≤ r.F+g ∧ Guest.Clean (y.mem 225).toNat y.mem ∧
      OrientSwitch.Frame r.F s.mem y.mem ∧ Edge.Fits (r.inputBits+1+2) (read n y.mem) := by
  rw [h.fallthrough last hn,PMF.map_comp]
  refine ⟨h.observed,?_⟩
  intro y hy
  obtain ⟨e,he,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
  obtain ⟨_,_,time,lo,hi,_,out,_⟩ := h.all e he
  have eq : read n e.state.mem = e.value := funext out.row
  exact ⟨rfl,time,lo,hi,out.clean,out.frame,eq.symm ▸ out.fit⟩

theorem run_at_end (fit : Fits c ρ δ) (calls : Signed.Calls Z T)
    (rate : ∀ j : ℕ, 2 ≤ j → (T j : ℝ) ≤ K * (j : ℝ) ^ (3 - δ))
    (eq : r.c = c) (h : Inputs r (B n L) (warmSize c n L))
    (host : P.length.size ≤ A n L) (cursor : r.F.size ≤ A n L) (entry : Entry r P Z s)
    (last : P.length = s.pc + (7047+32*Z.length)) :
    let dist := run P (observation c Z K B A n L) s
    dist.map (fun y => read n y.mem) = Orient.law c r.B r.t r.w r.xs r.ys Z T ∧
    ∀ y ∈ dist.support, y.halted = true ∧ y.time ≤ s.time+fee c Z K B A n L ∧
      r.F ≤ (y.mem 225).toNat ∧ (y.mem 225).toNat ≤ r.F+G c B n L ∧
      Guest.Clean (y.mem 225).toNat y.mem ∧ OrientSwitch.Frame r.F s.mem y.mem ∧
      Edge.Fits (r.inputBits+1+2) (read n y.mem) := by
  obtain ⟨_,paid⟩ := execute fit calls rate eq h host cursor entry
  subst c
  exact paid.at_end (List.getElem?_eq_none last.le) (Nat.lt_succ_self _)

open CVP ActualTags CVP.ParityMass CVP.FixedMoves CVP.ListCard
open GDD.Prob (eventProb)

/-- The geometric assumptions enter only here. The same paid search
distribution gives the lower bound for the real memory readout. -/
theorem success (fit : Fits c ρ δ) (calls : Signed.Calls Z T)
    (rate : ∀ j : ℕ, 2 ≤ j → (T j : ℝ) ≤ K * (j : ℝ) ^ (3 - δ))
    (eq : r.c = c) (h : Inputs r (B n L) (warmSize c n L))
    (host : P.length.size ≤ A n L) (cursor : r.F.size ≤ A n L) (entry : Entry r P Z s)
    {u : ℚ} {v : ℝ} {p : groupOf r.B} (large : CVP.Parameters.Large c n)
    (ind : LinearIndependent ℚ r.B.col) (pos : 0 < u)
    (adm : Grid.Admissible (groupOf r.B) (cold c n) (Real.sqrt (u : ℝ)))
    (goal : ‖origin r.t + (p : Ambient m)‖ ^ 2 = offset (groupOf r.B) (origin r.t))
    (usable : Usable r.B r.t p (tolerance c n u) v r.w)
    (gx : Lists.Good r.B (queries r.B r.t r.w).1 (tolerance c n u) (hot c n) (table n) r.xs)
    (gy : Lists.Good r.B (queries r.B r.t r.w).2 (tolerance c n u) (hot c n) (table n) r.ys) :
    ∃ μ, Execution r P Z T K s (fee c Z K B A n L) (G c B n L) μ ∧
      7/24 ≤ eventProb (μ.map fun e => read n e.state.mem) {x | Nearest r.B r.t x} := by
  obtain ⟨μ,paid⟩ := execute fit calls rate eq h host cursor entry
  refine ⟨μ,paid,?_⟩
  rw [paid.observed,eq]
  exact Orient.success fit large ind pos adm goal usable gx gy calls

#print axioms observation
#print axioms stopped
#print axioms observation_rate
#print axioms Execution.fallthrough
#print axioms Execution.at_end
#print axioms run_at_end
#print axioms success
end CVPRelease.OrientRate
