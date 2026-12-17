import ExactCVP.ReleaseRepeatBoost

/-!
# Boundary cases of the physical implementation

The empty vote works even for a guest that has no termination certificate.
For a single iteration the vote has precisely the original law. For two
iterations the only history producing a one is the all-true history.
-/
namespace CVPRelease.Repeat

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open RSA.RAM.Lib RSA.RAM.Lib.Compose Guest CVPRelease.Flow
open scoped ENNReal

variable {H G : Program} {F p L T : ℕ} {s : State} {x : List Bool}
    {μ : PMF (Exit Bool)} {y : Exit Bool}

theorem End.strict (h : End G F p L T s x y) :
    y.state.mem 229 = 1 ↔ y.state.mem 218 < 2 * y.state.mem 216 := by
  rw [h.bit, h.majority, h.rounds, h.count]
  simp [Verdict.word, Vote.majority]
  omega

theorem End.tie (h : End G F p L T s x y)
    (eq : 2 * y.state.mem 216 = y.state.mem 218) :
    y.value = false ∧ y.state.mem 229 = 0 := by
  have ne : y.state.mem 229 ≠ 1 := mt h.strict.mp (by omega)
  rw [h.bit] at ne ⊢
  cases hv : y.value with
  | false => exact ⟨rfl, rfl⟩
  | true => exact False.elim (ne (by rw [hv]; rfl))

/-- Zero iterations use 11 real ticks and never enter the guest.
No part of this assertion needs a trial hypothesis. -/
theorem zero (pl : Placed H s.pc (code s.pc G)) (st : Start F p 0 s x) (T : ℕ) :
    ∃ t : State, Clear.Path H s t 11 (bill s.pc G.length p 0 []) scratch ∧
      Run H G F p 0 s x T (PMF.pure ⟨false,t,11⟩) ∧
      t.pc = s.pc + (code s.pc G).length ∧ t.mem 216 = 0 ∧ t.mem 229 = 0 := by
  have loc := layout pl
  obtain ⟨u, first, ready⟩ := enter loc st
  obtain ⟨t, out⟩ := finish loc ready
  have path : Clear.Path H s t 11 (bill s.pc G.length p 0 []) scratch := by
    have a : {216,217,221,222} ⊆ scratch := by
      intro i hi
      simp at hi
      rw [mem_scratch]
      omega
    have b : {223,229} ⊆ scratch := by
      intro i hi
      simp at hi
      rw [mem_scratch]
      omega
    exact (first.enlarge a).join (out.path.enlarge b)
  let z : Exit (List Visit) := ⟨[],t,11⟩
  have recd : Recorded H G F p 0 s x T (PMF.pure z) := by
    constructor
    · have seg := (at_entry H t ([] : List Visit)).prepend path.run_eq
      rw [PMF.pure_map] at seg
      exact seg.weaken (by simp [steps, loopTicks])
    · rw [PMF.pure_map, Vote.draws]
      rfl
    · intro w hw
      obtain rfl := (PMF.mem_support_pure_iff ..).mp hw
      exact ⟨u, _, first, Trace.done ready out, rfl⟩
  have run := recd.run st.well
  rw [PMF.pure_map] at run
  exact ⟨t, path, run, out.next.trans (nextPC ..), (out.preserve ready).2.1, out.bit⟩

theorem Run.one (h : Run H G F p 1 s x T μ) : μ.map Verdict.registerBit = Vote.trialBit G x T := by
  rw [h.answer, Vote.repeated, Vote.voteLaw, Vote.counts, Vote.counts, PMF.pure_bind,
    PMF.map_comp]
  have eq : Vote.majority 1 ∘ Vote.addVote 0 = id := by funext b; cases b <;> rfl
  rw [eq, PMF.map_id]

/-- A two-call decision has exactly the square of the true mass. -/
theorem Run.two (h : Run H G F p 2 s x T μ) :
    μ.toOuterMeasure {y | y.state.mem 229 = 1} = (Vote.trialBit G x T true)^2 := by
  obtain ⟨ν, recd, eq⟩ := h.recorded
  rw [eq, PMF.toOuterMeasure_map_apply]
  have prod := recd.product [true,true] rfl
  rw [List.map_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_cons,
    List.prod_nil, mul_one, ← pow_two] at prod
  rw [← prod, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  apply PMF.toOuterMeasure_apply_eq_of_inter_support_eq
  ext z
  by_cases hz : z ∈ ν.support
  · have bit := (recd.valid z hz).terminal
    obtain ⟨_, _, out, _⟩ := bit
    have len : (observed z).length = 2 := by
      rw [observed, replies, List.length_map, (recd.valid z hz).length]
    change (z.state.mem 229 = 1 ∧ z ∈ ν.support) ↔ (observed z = [true,true] ∧ z ∈ ν.support)
    rw [out.bit, and_iff_left hz, and_iff_left hz]
    generalize observed z = bs at len ⊢
    obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp len
    cases a <;> cases b <;> decide
  · simp [hz]

/-- Both orders of a mixed pair contribute to the physical tie event. -/
theorem Run.two_tie (h : Run H G F p 2 s x T μ) :
    μ.toOuterMeasure {y | y.state.mem 216 = 1 ∧ y.state.mem 229 = 0} =
      Vote.trialBit G x T true * Vote.trialBit G x T false +
      Vote.trialBit G x T false * Vote.trialBit G x T true := by
  have tie : μ.toOuterMeasure {y | y.state.mem 216 = 1 ∧ y.state.mem 229 = 0} =
      μ.map readCount 1 := by
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    apply PMF.toOuterMeasure_apply_eq_of_inter_support_eq
    ext y
    constructor
    · rintro ⟨⟨a, _⟩, hy⟩
      exact ⟨show readCount y = 1 by rw [readCount, a]; rfl, hy⟩
    · rintro ⟨a, hy⟩
      change readCount y = 1 at a
      have ok := h.valid y hy
      have count : y.state.mem 216 = 1 := by rw [ok.count, a]; rfl
      exact ⟨⟨count, (ok.tie (by rw [count, ok.rounds]; decide)).2⟩, hy⟩
  rw [tie, h.counts, Vote.counts, Vote.counts, Vote.counts, PMF.pure_bind,
    PMF.bind_map, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp [Function.comp_apply, PMF.map_apply, tsum_fintype, Vote.addVote]

#print axioms zero
#print axioms End.tie
#print axioms Run.one
#print axioms Run.two
#print axioms Run.two_tie

end CVPRelease.Repeat
