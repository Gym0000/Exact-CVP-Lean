import ExactCVP.ReleaseRepeatCost

/-!
# The returning count and decision

Both marginals are read directly from the final machine memory. The same
distribution supports resumption and retains a coupling to the complete
chronological record of the calls.
-/
namespace CVPRelease.Repeat

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open RSA.RAM.Lib RSA.RAM.Lib.Compose Guest CVPRelease.Flow
open scoped ENNReal

def readCount (y : Exit Bool) := (y.state.mem 216).toNat

/-- Discard the mathematical visit list without changing the state or ticks. -/
def report (L : ℕ) (z : Exit (List Visit)) : Exit Bool :=
  ⟨Vote.majority L (Vote.tally (observed z)), z.state, z.ticks⟩

/-- The caller's buffer and parameter registers still satisfy the full
entry convention. The guest bank is clean, even after an erroneous vote. -/
structure End (G : Program) (F p L T : ℕ) (s : State) (x : List Bool) (y : Exit Bool) : Prop
    extends Start F p L y.state x where
  next : y.state.pc = s.pc + (code s.pc G).length
  bit : y.state.mem 229 = Verdict.word y.value
  count : y.state.mem 216 = (readCount y : ℤ)
  countBound : readCount y ≤ L
  majority : y.value = Vote.majority L (readCount y)
  diff : y.state.mem 223 = margin L (readCount y)
  left : y.state.mem 217 = 0
  regs : Regs F 0 y.state.mem
  same : SameOutside scratch s.mem y.state.mem
  saved : ∀ i ≤ x.length, y.state.mem (p+i) = s.mem (p+i)
  ticks : y.ticks ≤ steps x.length T L
  timeBound : y.state.time ≤ s.time + time F p s.pc G.length x.length T L
  peakElapsed : y.state.peak ≤ s.peak + 2 * (y.state.time - s.time)
  peakBound : y.state.peak ≤ s.peak + 2 * time F p s.pc G.length x.length T L

structure Run (H G : Program) (F p L : ℕ) (s : State) (x : List Bool) (T : ℕ)
    (μ : PMF (Exit Bool)) : Prop where
  physical : Segment H s (steps x.length T L) μ
  law : μ.map Exit.value = Vote.repeated G x T L
  answer : μ.map Verdict.registerBit = Vote.repeated G x T L
  counts : μ.map readCount = Vote.counts (Vote.trialBit G x T) L
  valid : ∀ y ∈ μ.support, End G F p L T s x y
  recorded : ∃ ν, Recorded H G F p L s x T ν ∧ μ = ν.map (report L)

variable {H G : Program} {F p L T : ℕ} {s : State} {x : List Bool}
    {total correct : Memory → Prop} {μ : PMF (Exit Bool)} {ν : PMF (Exit (List Visit))}
    {y : Exit Bool} {z : Exit (List Visit)}

theorem History.terminal (h : History H G F p L s x T z) :
    ∃ u, Ready s.pc G.length F p L 0 (Vote.tally (observed z)) u x ∧
      Finish H s.pc G.length L (Vote.tally (observed z)) u z.state ∧
      SameOutside scratch s.mem u.mem := by
  obtain ⟨t, w, first, tr, rfl⟩ := h
  obtain ⟨u, ready, out, same⟩ := tr.terminal
  rw [Nat.zero_add] at ready out
  refine ⟨u, ready, out, (first.frame.mono ?_).trans same⟩
  intro i hi
  simp at hi
  rw [mem_scratch]
  omega

theorem History.count (h : History H G F p L s x T z) :
    readCount (report L z) = Vote.tally (observed z) := by
  obtain ⟨_, ready, out, _⟩ := h.terminal
  change (z.state.mem 216).toNat = _
  rw [(out.preserve ready).2.1, Int.toNat_natCast]

theorem Recorded.end_of_run (h : Recorded H G F p L s x T ν) (wf : WellFormed s)
    (hz : z ∈ ν.support) : End G F p L T s x (report L z) := by
  have hist := h.valid z hz
  obtain ⟨u, ready, out, frame⟩ := hist.terminal
  obtain ⟨st, count, left, regs⟩ := out.preserve ready
  have same := frame.trans out.same
  have hp := st.low
  obtain ⟨elapsed, peak⟩ := h.peak wf hz
  refine ⟨st, out.next.trans (nextPC ..), out.bit, ?_, ?_, ?_, ?_, left, regs, same, ?_,
    hist.bounds.2, hist.bounds.1, elapsed, peak⟩
  · rw [hist.count]
    exact count
  · rw [hist.count]
    exact hist.count_le
  · rw [hist.count]
    rfl
  · rw [hist.count]
    exact out.diff
  · intro i _
    exact same _ (by rw [mem_scratch]; omega)

theorem map_on {α β : Type} {q : PMF α} {f g : α → β}
    (eq : ∀ a ∈ q.support, f a = g a) : q.map f = q.map g := by
  rw [PMF.map, PMF.map]
  apply Flow.bind_on
  intro a ha
  simp only [Function.comp_apply, eq a ha]

theorem Recorded.tallyLaw (h : Recorded H G F p L s x T ν) :
    ν.map (Vote.tally ∘ observed) = Vote.counts (Vote.trialBit G x T) L := by
  have eq := Vote.counts_eq_draws (Vote.trialBit G x T) id L
  simp only [PMF.map_id, List.map_id] at eq
  rw [← PMF.map_comp, h.law]
  exact eq.symm

theorem Recorded.run (h : Recorded H G F p L s x T ν) (wf : WellFormed s) :
    Run H G F p L s x T (ν.map (report L)) := by
  have law : (ν.map (report L)).map Exit.value = Vote.repeated G x T L := by
    rw [PMF.map_comp, Vote.repeated, Vote.voteLaw, ← h.tallyLaw, PMF.map_comp]
    rfl
  have valid : ∀ y ∈ (ν.map (report L)).support, End G F p L T s x y := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    exact h.end_of_run wf hz
  refine ⟨h.physical.map (fun vs => Vote.majority L (Vote.tally (replies vs))),
    law, ?_, ?_, valid, ν, h, rfl⟩
  · rw [← law]
    apply map_on
    intro y hy
    rw [Verdict.registerBit, (valid y hy).bit]
    cases y.value <;> decide
  · rw [PMF.map_comp, ← h.tallyLaw]
    exact map_on fun z hz => (h.valid z hz).count

/-- Full execution from the live caller to the actual next instruction.
The host distribution and the joint reply law follow from the single trial. -/
theorem repeat_call (pl : Placed H s.pc (code s.pc G)) (st : Start F p L s x)
    (spec : Spec.Trial G x T total correct) :
    ∃ μ, Run H G F p L s x T μ := by
  obtain ⟨ν, h⟩ := record pl st spec
  exact ⟨_, h.run st.well⟩

theorem Run.joint (h : Run H G F p L s x T μ) :
    μ.map (fun y => (readCount y, Verdict.registerBit y)) =
      (Vote.counts (Vote.trialBit G x T) L).map (fun c => (c, Vote.majority L c)) := by
  rw [← h.counts, PMF.map_comp]
  apply map_on
  intro y hy
  have ok := h.valid y hy
  simp only [Function.comp_apply, Verdict.registerBit, ok.bit, ← ok.majority]
  cases y.value <;> rfl

/-- Even after projecting away the record, each supported return has
the complete physical history and its two exact accounting equations. -/
theorem Run.history (h : Run H G F p L s x T μ) (hy : y ∈ μ.support) :
    ∃ vs : List Visit, History H G F p L s x T ⟨vs, y.state, y.ticks⟩ ∧
      vs.length = L ∧ readCount y = Vote.tally (replies vs) ∧
      y.state.time = s.time + bill s.pc G.length p L vs ∧ y.ticks = tickBill L vs := by
  obtain ⟨q, hq, eq⟩ := h.recorded
  rw [eq] at hy
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
  have hist := hq.valid z hz
  exact ⟨z.value, hist, hist.length, hist.count, hist.exact⟩

theorem Run.mass (h : Run H G F p L s x T μ) (b : Bool) :
    μ.toOuterMeasure {y | End G F p L T s x y ∧ y.state.mem 229 = Verdict.word b} =
      Vote.repeated G x T L b := by
  rw [← h.law, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  apply PMF.toOuterMeasure_apply_eq_of_inter_support_eq
  ext y
  constructor
  · rintro ⟨⟨ok, bit⟩, hy⟩
    exact ⟨Verdict.word_injective (ok.bit.symm.trans bit), hy⟩
  · rintro ⟨eq, hy⟩
    have ok := h.valid y hy
    exact ⟨⟨ok, ok.bit.trans (congrArg Verdict.word eq)⟩, hy⟩

#print axioms repeat_call
#print axioms Run.joint
#print axioms Run.history
#print axioms Run.mass

end CVPRelease.Repeat
