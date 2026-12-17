import ExactCVP.ReleaseRoundStackBack

/-! # One paid stochastic trial between two deterministic stack fragments -/

namespace CVPRelease.RoundStack

open LinftySVP.Algorithm (Program State)
open RoundImage (Core Body Base Begin Back)
open TurnStack (Paid Pushed Popped pushOps popOps pushWrites popWrites)
open Spec (Coeff)
open TurnTable (Request)
open FlagImage (Stage)
open CVPRelease.Flow (Exit)

variable {m n : ℕ}

/-- Each outer exit is paired with the worker exit which entered its pop.
The two distributions can have different supports and durations. -/
structure Trial (P : Program) (r : Core m n) (body : Body) (s : State)
    (F inc k : ℕ) (law : PMF (Coeff n)) (a : State) (μ ν : PMF (Exit (Coeff n))) : Prop where
  entry : TurnStack.Entry F s.mem
  first : Paid P (pushOps bank) (F+38) (width r) (pushWrites F bank) s a
  saved : Pushed F bank s.mem a.mem
  start : Start P r body (slot s.pc) F inc a
  worker : Stage P a k law (Output body a (F+38) (F+inc) r.width) μ
  stage : Stage P s (fee r k) law (Restored r (s.pc + (wrap body s.pc).length) F inc s) ν
  trace : ∀ e ∈ ν.support, ∃ g ∈ μ.support, e.value = g.value ∧
    e.ticks = 119 + (g.ticks + 119) ∧
    Paid P (popOps bank) (F+38) (width r) (popWrites bank) g.state e.state ∧
    Popped bank s.mem g.state.mem e.state.mem

variable {r : Core m n} {P : Program} {body : Body} {F inc d k : ℕ}
    {s a : State} {rs : List Request} {x : Option (Coeff n)}
    {law : PMF (Coeff n)} {μ ν : PMF (Exit (Coeff n))}

/-- The prefix is executed before invoking the worker hypothesis. Its input
state is determined by the physical program at the caller's own PC. -/
theorem trial (base : Base r) (entry : Begin r rs d F inc x s)
    (here : Guest.Placed P s.pc (wrap body s.pc))
    (worker : ∀ a : State, Pushed F bank s.mem a.mem → Start P r body (slot s.pc) F inc a →
      ∃ μ, Stage P a k law (Output body a (F+38) (F+inc) r.width) μ) :
    ∃ a μ ν, Trial P r body s F inc k law a μ ν := by
  obtain ⟨a, pre, saved, start, last⟩ := enter base entry here
  obtain ⟨μ, work⟩ := worker a saved start
  have close (g : Exit (Coeff n)) (hg : g ∈ μ.support)
      (out : Output body a (F+38) (F+inc) r.width g.value g.state) :
      ∃ t, Paid P (popOps bank) (F+38) (width r) (popWrites bank) g.state t ∧
        Popped bank s.mem g.state.mem t.mem ∧
        Restored r (s.pc + (wrap body s.pc).length) F inc s g.value t :=
    leave entry start saved last out
      (Verdict.run_wellFormed P _ start.well (work.segment.physical g hg))
  have tail (g : Exit (Coeff n)) (hg : g ∈ μ.support)
      (out : Output body a (F+38) (F+inc) r.width g.value g.state) :
      ∃ t, Paid P (popOps bank) (F+38) (width r) (popWrites bank) g.state t ∧
        Restored r (s.pc + (wrap body s.pc).length) F inc s g.value t := by
    obtain ⟨t, paid, _, done⟩ := close g hg out
    exact ⟨t, paid, done⟩
  obtain ⟨ν, wrapped, trace⟩ := TurnStack.splice pre work tail
  rw [TurnStack.push_length, TurnStack.pop_length, steps] at wrapped trace
  have room : F+38 ≤ r.top := by
    obtain ⟨g, hg⟩ := μ.support_nonempty
    exact ((work.post g hg).1.bound start.capacity).1
  have budget := Nat.add_le_add (side_le room) (Nat.add_le_add_left (side_le room) k)
  refine ⟨a, μ, ν, ⟨saved.high, entry.ptr, entry.clean⟩, pre, saved, start, work,
    ⟨wrapped.segment.weaken budget, wrapped.law,
    fun e he => ⟨(wrapped.post e he).1, (wrapped.post e he).2.trans
      (Nat.add_le_add_left budget _)⟩⟩, ?_⟩
  intro e he
  obtain ⟨g, hg, val, tick, paid⟩ := trace e he
  obtain ⟨t, same, popped, _⟩ := close g hg (work.post g hg).1
  have eq : e.state = t := (PMF.mem_support_pure_iff ..).mp (by
    rw [← same.run_eq, paid.run_eq, PMF.mem_support_pure_iff])
  exact ⟨g, hg, val, tick, paid, eq.symm ▸ popped⟩

namespace Trial

variable (h : Trial P r body s F inc k law a μ ν)
include h

theorem back : Stage P s (fee r k) law (Back r (s.pc + (wrap body s.pc).length) F inc s) ν :=
  TurnStack.post_of_stage h.stage (fun _ _ out => out.toBack)

theorem read_law : ν.map (fun e => OrientFork.read n e.state.mem) = law := by
  rw [← h.stage.law]
  exact Flow.bind_on fun e he => congrArg PMF.pure (h.stage.post e he).1.stack.row.read_eq

/-- Both block charges are the charges at the memories actually encountered.
Only the time spent in the middle is variable beyond these two charges. -/
theorem account (e : Exit (Coeff n)) (he : e ∈ ν.support) :
    ∃ g ∈ μ.support, e.value = g.value ∧ e.ticks = g.ticks + 238 ∧
      e.state.time = s.time + Clear.blockCharge (pushOps bank) s.mem +
        (g.state.time - a.time) + Clear.blockCharge (popOps bank) g.state.mem ∧
      e.state.time ≤ s.time + (g.state.time - a.time) + 2 * side r ∧
      e.state.mem 217 = g.state.mem 217 ∧ e.state.mem 225 = g.state.mem 225 ∧
      e.state.mem 212 = g.state.mem 225 ∧ ∀ i, 258 ≤ i → e.state.mem i = g.state.mem i := by
  obtain ⟨g, hg, value, tick, pay, pop⟩ := h.trace e he
  have spent := LinkRate.run_time_le (h.worker.segment.physical g hg)
  have limit := side_le ((h.worker.post g hg).1.bound h.start.capacity).1
  obtain ⟨ptr, stop, rest⟩ := pop.outputs valid
  refine ⟨g, hg, value, by omega, ?_, ?_, ptr, stop, pop.cursor, rest⟩
  · rw [← h.first.clock, Nat.add_sub_of_le spent, pay.clock]
  · have first := h.first.time
    have last := pay.time
    rw [TurnStack.push_length, steps] at first
    rw [TurnStack.pop_length, steps] at last
    omega

end Trial

#print axioms trial
#print axioms Trial.back
#print axioms Trial.read_law
#print axioms Trial.account

end CVPRelease.RoundStack
