import ExactCVP.ReleaseTapeRAMPair

/-!
# Independence at a realized caller boundary

The clock observed here is the **incoming** clock. The new sample may affect
its own instruction charges. In particular the continuation retains the new
time and peak, without asserting independence from these new counters.
-/

namespace CVPRelease.TapeRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit

variable {α β γ : Type} {prior : PMF (Flow.Exit α)} {ν : PMF β}
  {finish : Flow.Exit α → β → LinftySVP.Algorithm.State}
  {P : LinftySVP.Algorithm.Program} {s : LinftySVP.Algorithm.State} {B k : ℕ}

/-- Read the sample back from memory. The observer of the old exit can
inspect its entire history, including its state, sampled value and duration. -/
theorem fresh_observe (k : ℕ) (past : Flow.Exit α → γ)
    (read : Flow.Exit α → LinftySVP.Algorithm.State → β)
    (correct : ∀ x ∈ prior.support, ∀ a, read x (finish x a) = a) :
    (fresh prior ν finish k).map (fun y => (past y.value.1, read y.value.1 y.state)) =
      independent (prior.map past) ν := by
  rw [fresh, PMF.map_bind, independent, PMF.bind_map]
  apply Flow.bind_on
  intro x hx
  rw [PMF.map_comp]
  apply congrArg (PMF.map · ν)
  funext a
  exact congrArg (Prod.mk (past x)) (correct x hx a)

/-- The continuation receives the actual number of remaining instructions
on each path, not the worst-case duration subtracted on all paths. -/
theorem fresh_resume
    (seg : Flow.Segment P s (B+k) (fresh prior ν finish k)) {N : ℕ} (hn : B+k ≤ N) :
    run P N s = prior.bind fun x =>
      ν.bind fun a => run P (N-(x.ticks+k)) (finish x a) := by
  rw [seg.resume N hn, fresh, PMF.bind_bind]
  simp only [PMF.bind_map]
  rfl

def history (x : Flow.Exit α) := (x.ticks, x.state.time, x.state.pc)

theorem tape_independent (first : Flow.Segment P s B prior)
    (p : Flow.Exit α → ℕ) (L : ℕ)
    (ready : ∀ x ∈ prior.support, 257 < p x ∧ Args x.state.mem (p x) L ∧
      x.state.halted = false ∧ At P x.state.pc (image tapeText x.state.pc)) :
    let joint := fresh prior (tapeLaw L) (fun x => tapeOut x.state) (tapeTicks L)
    Flow.Segment P s (B+tapeTicks L) joint ∧
    joint.map (fun y => (history y.value.1, Draw.observe (p y.value.1) L y.state)) =
      independent (prior.map history) (tapeLaw L) ∧
    ∀ N ≥ B+tapeTicks L, run P N s = prior.bind fun x =>
      (tapeLaw L).bind fun t => run P (N-(x.ticks+tapeTicks L)) (tapeOut x.state t) := by
  obtain ⟨seg, path⟩ := tape_after first p L ready
  refine ⟨seg, fresh_observe _ history (fun x => Draw.observe (p x) L) ?_,
    fun _ hn => fresh_resume seg hn⟩
  intro x hx t
  funext i
  rw [Draw.observe, (path x hx).resident t i]
  cases t i <;> decide

theorem number_independent (first : Flow.Segment P s B prior)
    (p : Flow.Exit α → ℕ) (L : ℕ)
    (ready : ∀ x ∈ prior.support, 257 < p x ∧ Args x.state.mem (p x) L ∧
      x.state.halted = false ∧ At P x.state.pc (image numberText x.state.pc)) :
    ∃ finish,
      let joint := fresh prior (numberLaw L) finish (numberTicks L)
      Flow.Segment P s (B+numberTicks L) joint ∧
      joint.map (fun y => (history y.value.1, readTicket L y.state)) =
        independent (prior.map history) (Walk.uniform (Nat.two_pow_pos L)) ∧
      (∀ x ∈ prior.support, ∀ a, (finish x a).mem 20 = (a.val : ℤ) ∧
        bits ((finish x a).mem 20) ≤ L) ∧
      ∀ N ≥ B+numberTicks L, run P N s = prior.bind fun x =>
        (numberLaw L).bind fun a => run P (N-(x.ticks+numberTicks L)) (finish x a) := by
  obtain ⟨finish, seg, path⟩ := number_after first p L ready
  exact ⟨finish, seg, fresh_observe _ history (fun _ => readTicket L)
    (fun x hx => (path x hx).read), fun x hx => (path x hx).result,
    fun _ hn => fresh_resume seg hn⟩

open scoped ENNReal in
/-- A pointwise check of every tape mass, including the empty tape. -/
theorem tape_probability {w : Window} {p L : ℕ} (path : TapeRun w P s p L) (t : Tape L) :
    (run P (tapeTicks L) s).map (Draw.observe p L) t = ((2 : ℝ≥0∞)^L)⁻¹ := by
  rw [path.marginal]
  exact Pilot.B.drawUniform_bits t

open scoped ENNReal in
theorem number_probability {w : Window} {p L : ℕ} {ret : Ticket L → LinftySVP.Algorithm.State}
    (path : NumberRun w P s p L ret) (a : Ticket L) :
    (run P (numberTicks L) s).map (readTicket L) a = ((2 : ℝ≥0∞)^L)⁻¹ := by
  rw [path.marginal, Walk.uniform_apply]
  simp

end CVPRelease.TapeRAM
