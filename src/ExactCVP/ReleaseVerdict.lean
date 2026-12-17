import ExactCVP.ReleaseInvoke
import ExactCVP.ReleaseVote
import ExactCVP.ReleaseClear
import ExactCVP.ReleaseAddress
import ExactCVP.ReleaseVerdictLaw

/-!
# Physical decision and release for an embedded triangle solver

Place `code pc` at `pc = boundary base G.length`. The first sixteen
instructions read both guest cells and put the decision in 229. The
remaining eleven instructions are the supplied cleanup loop, relocated
to `pc + 16`. The host returns live to the following caller instruction.

* `readback_runs` certifies the fixed library text and its full write prefix.
* `run_readback` gives the live intermediate state with the original image.
* `run_tail` works at any PC. `run_verdict` specializes it to the guest boundary.
* `finish_contract` appends the tail to an existing invocation, and
  `triangle` transfers the solver guarantee to the physical register.
-/

namespace CVPRelease.Verdict

open LinftySVP.Algorithm Guest Simulation CVPRelease.Flow
open scoped ENNReal

variable {H G : Program} {base F T : ℕ} {s : State} {g : Memory} {xs : List ℕ}
  {x : List Bool} {ν : PMF (Exit Bool)}

/-- A boundary entry with only the live host ABI. The returned witness
includes the intermediate run, the physical writes, the exact clock and
the complete caller frame. No guest success or buffer predicate is needed. -/
theorem run_verdict (high : 257 ≤ F) (live : s.halted = false)
    (start : s.pc = boundary base G.length)
    (place : Placed H (boundary base G.length) (code (boundary base G.length)))
    (regs : Regs F xs.length s.mem) (image : Image F g xs s.mem) :
    let pc := boundary base G.length
    ∃ t : State, run H (10 * xs.length + 18) s = PMF.pure t ∧
      t.halted = false ∧ t.pc = pc + 27 ∧ t.mem 229 = word (Vote.observe g) ∧
      t.mem 229 = (if g 0 = 1 ∧ g 1 = 2 then 1 else 0) ∧
      Regs F 0 t.mem ∧ Clean F t.mem ∧ Frame F s.mem t.mem ∧
      t.time = s.time + bill F pc g xs ∧
      t.time ≤ s.time + readBudget F (g 0) (g 1) +
        (overhead F pc xs.length + 2 * logBits F xs) ∧
      TailRun H pc F g xs s t := by
  obtain ⟨t, h⟩ := run_tail high live start place regs image
  refine ⟨t, ?_, h.live, h.next, h.answer, ?_, h.regs, h.clean, h.frame, h.time, ?_, h⟩
  · rw [← steps_eq, h.run_eq]
  · rw [h.answer]
    simp [word, Vote.observe, Vote.observeCells]
  · rw [h.time, Nat.add_assoc s.time]
    exact Nat.add_le_add_left (bill_linear ..) _

theorem word_injective : Function.Injective word := by
  intro a b eq
  cases a <;> cases b <;> simp_all [word]

/-- The exact probability mass of either physical answer. All support
conditions, including the clean return and cost bound, hold simultaneously. -/
theorem Contract.mass (h : Contract H G F base s x xs T ν) (b : Bool) :
    ν.toOuterMeasure {z | Returned F base G.length T s xs z ∧ z.state.mem 229 = word b} =
      Vote.trialBit G x T b := by
  rw [← h.exactLaw, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  apply PMF.toOuterMeasure_apply_eq_of_inter_support_eq
  ext z
  constructor
  · rintro ⟨⟨ret, answer⟩, hz⟩
    exact ⟨word_injective (ret.answer.symm.trans answer), hz⟩
  · rintro ⟨eq, hz⟩
    have ret := h.returned z hz
    exact ⟨⟨ret, ret.answer.trans (congrArg word eq)⟩, hz⟩

/-- Transfer the stand-alone triangle rate and success event to the
actual answer register of a released invocation. The input and one-step
simulation hypotheses concern entry into the guest. The tail itself
requires only the boundary facts of `run_verdict`. -/
theorem triangle {δ : ℝ} (solver : Spec.Triangle G δ) :
    ∃ (T : ℕ → ℕ) (K : ℕ), 0 < K ∧
      (∀ n : ℕ, 2 ≤ n → (T n : ℝ) ≤ K * (n : ℝ) ^ ((3 : ℝ) - δ)) ∧
      ∀ (n : ℕ) (A B C : Spec.Edge n), 2 ≤ n →
        Spec.Bounded A → Spec.Bounded B → Spec.Bounded C →
        ∃ b : Bool, (b = true ↔ Spec.Zero A B C) ∧
          ∀ (H : Program) (base F : ℕ) (s : State) (xs : List ℕ),
            One H G base F → Invoke.Entry F base s (Spec.zwtBits A B C) xs →
            Placed H (boundary base G.length) (code (boundary base G.length)) →
            ∃ ν : PMF (Exit Bool),
              Contract H G F base s (Spec.zwtBits A B C) xs (T n) ν ∧
              ν.map registerBit = Vote.trialBit G (Spec.zwtBits A B C) (T n) ∧
              (2 : ℝ≥0∞) / 3 ≤ ν.toOuterMeasure
                {z | Returned F base G.length (T n) s xs z ∧ z.state.mem 229 = word b} := by
  obtain ⟨time, K, pos, rate, _, solve⟩ := Vote.triangle_uniform solver
  refine ⟨time, K, pos, rate, ?_⟩
  intro n A B C hn ha hb hc
  obtain ⟨b, truth, guarantee⟩ := solve n A B C hn ha hb hc
  refine ⟨b, truth, ?_⟩
  intro host atBase bank initial journal one entry place
  obtain ⟨q, contract⟩ := invoke_verdict one entry guarantee.trial place
  refine ⟨q, contract, contract.registerLaw, ?_⟩
  rw [contract.mass]
  exact Vote.trialBit_success guarantee.trial

#print axioms code
#print axioms text
#print axioms readback_runs
#print axioms run_readback
#print axioms run_tail
#print axioms run_verdict
#print axioms finish_contract
#print axioms Contract.mass
#print axioms triangle

end CVPRelease.Verdict
