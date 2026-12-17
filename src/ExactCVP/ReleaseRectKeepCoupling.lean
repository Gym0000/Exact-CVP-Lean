import ExactCVP.ReleaseRectKeepTagged

/-!
# Reusable views of the same placed run

The joint projection includes the branch-dependent frontier and time.
The tagged stage is suitable for composition with a caller whose next
step uses both the returned candidate and the restored input bank.
-/
namespace CVPRelease.RectKeep

open LinftySVP.Algorithm (Memory State Program run bits addressBits WellFormed)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RectSetup (Bank Raw Space Ports Payload rowWidth coeffWidth)
open RecoverRows (Answer)
open CVPRelease.Flow
open CVP.Parameters (Schedule Fits)
open CVP.Parameters renaming block → exponent

variable {p : Bank} {n a b c d q : ℕ} {m u : Memory} {W : Window}
  {C : Twice.Cleared d n} {D : RecoverRows.Arrays n a b q}
  {R : Twice.Tables n a b c} {h : Spec.Coeff n} {H Z : Program} {s t : State}
variable {T : ℕ → ℕ} {plan : Schedule} {K : ℕ} {ρ δ : ℝ}
  {μ ν : PMF (Exit (Answer a b c n))} {x y : Exit (Answer a b c n)}

/-- The pushforward preserves the correlation of the raw guest's result,
flag, frontier and duration. Both clocks include the actual connector costs. -/
theorem Complete.coupling (e : Complete H Z T plan K p C D R h s ν) :
    ∃ t μ, Entry H p C D R h s t ∧ GuestRun H Z T plan K p C D R h t μ ∧
      ν.map (fun y => (y.value, y.state.mem 210, y.state.mem 111, y.ticks, y.state.time)) =
        μ.map (fun x => (x.value, x.state.mem 141, x.state.mem 111, x.ticks+407,
          x.state.time + Clear.blockCharge leaveOps x.state.mem)) := by
  obtain ⟨t, μ, f, entry, body, last, rfl⟩ := e.traced
  refine ⟨t, μ, entry, body, ?_⟩
  rw [PMF.map_comp]
  apply Repeat.map_on
  intro x hx
  simp only [Function.comp_apply, finish, (last x hx).out.reported.flag,
    (last x hx).frontier, (last x hx).path.clock, show 200+(x.ticks+207) = x.ticks+407 by omega]

/-- The exact cost relative to the original caller, with the middle
interval measured at the actual guest exit of this branch. -/
theorem Complete.clock (e : Complete H Z T plan K p C D R h s ν)
    (y) (hy : y ∈ ν.support) :
    ∃ t μ x, Entry H p C D R h s t ∧ GuestRun H Z T plan K p C D R h t μ ∧
      x ∈ μ.support ∧ Restore H p.free c s.mem x.state y.state ∧
      y.value = x.value ∧ y.ticks = x.ticks+407 ∧
      y.state.time = s.time + (x.state.time - t.time) + 2*transferCost p.free s.mem +
        213 + p.free.size + 2*(p.free+66).size + reportBits x.state.mem := by
  obtain ⟨t, μ, x, entry, body, hx, last, val, fuel⟩ := e.route y hy
  have res := body.result x hx
  have start := entry.path.clock
  rw [enter_cost entry.input] at start
  have finish := last.path.clock
  rw [leave_cost entry.input.space.high res.header.dst (entry.retained res)] at finish
  have mono := FasterSVP.RAM.run_time_mono H _ t _ (body.physical.physical x hx)
  exact ⟨t, μ, x, entry, body, hx, last, val, by omega, by omega⟩

/-- Attach the tag read from RAM, retaining the original state and ticks. -/
def withTag (x : Exit (Answer a b c n)) : Exit (ℤ × Answer a b c n) :=
  ⟨(x.state.mem 210, x.value), x.state, x.ticks⟩

theorem Tagged.stage (e : Tagged H Z T plan K p C D R h s ν) :
    FlagImage.Stage H s (bill plan K Z s.pc p C D R h (width s.mem))
      (taggedLaw Z T C R h) (fun v z => z.mem 210 = v.1 ∧ Result Z p C D R h s v.2 z)
      (ν.map withTag) := by
  have seg := (remember_segment e.toComplete.stage.segment).map
    (fun x => (x.state.mem 210, x.value))
  rw [PMF.map_comp] at seg
  refine ⟨seg, ?_, ?_⟩
  · rw [PMF.map_comp]
    exact e.marked
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    obtain ⟨out, paid⟩ := e.toComplete.stage.post x hx
    exact ⟨⟨rfl, out⟩, paid⟩

/-- The failure alternative has the same clean frontier and exact caller
postconditions. In particular it cannot silently skip any of the loads. -/
theorem Complete.failed (e : Complete H Z T plan K p C D R h s ν)
    (y) (hy : y ∈ ν.support) (off : y.state.mem 210 = 0) :
    (∀ j, 134 ≤ j → j < 200 → y.state.mem j = s.mem j) ∧
    y.state.mem 257 = s.mem 257 ∧ y.state.mem 214 = ((p.free+66 : ℕ) : ℤ) ∧
    observe n y.state.mem =
      ((0,0,0), R.decode h (Incumbent.fallback (R.input C h))) ∧
    Candidate n (coeffWidth D R h + 2)
      (R.decode h (Incumbent.fallback (R.input C h))) y.state.mem := by
  have out := e.result y hy
  exact ⟨out.bank, out.gap, out.answer, out.fallback off⟩

#print axioms Complete.coupling
#print axioms Complete.clock
#print axioms Tagged.stage
#print axioms Complete.failed

end CVPRelease.RectKeep

