import ExactCVP.ReleaseOutStreamCall

/-!
# Encoding and invoking a decision program in one host

The guest observes only the tags installed by the physical encoder.
The law is stated at the live return to the host, including paths on
which the decision program produced a malformed reply.
-/

namespace CVPRelease.OutStream

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RSA.RAM.Lib.Build (Trace)
open CVPBase.Encoding Pilot.B
open CVPRelease.Flow
open scoped ENNReal

/-- Both fragments are linked at their actual addresses. -/
def boolCode (pc : ℕ) (G : Program) : Program :=
  code stream pc ++ BoolCall.code (pc+51) G

theorem boolCode_length (pc : ℕ) (G : Program) :
    (boolCode pc G).length = 93 + 16*G.length := by
  rw [boolCode, List.length_append, code_length, BoolCall.size,
    show (lowered stream).size = 51 from rfl]
  omega

/-- A complete caller-visible path after encoding and calling the guest. -/
structure DecisionEnd (w : Window) (F p g T k : ℕ) (s : State) (xs : List ℤ)
    (y : Exit Bool) : Prop where
  live : y.state.halted = false
  well : WellFormed y.state
  next : y.state.pc = s.pc + (93 + 16*g)
  bit : y.state.mem 229 = Verdict.word y.value
  clean : Guest.Clean F y.state.mem
  saved : ∀ i ≤ (encode xs).length, y.state.mem (p+i) = loadBits (encode xs) i
  frame : ∀ i < F, (i < 220 ∨ 240 ≤ i) → i ∉ writes p (1+(encode xs).length) →
    y.state.mem i = s.mem i
  elapsed : y.state.time ≤ s.time + (time w (s.pc+51) false xs.length k +
    BoolCall.time F (s.pc+51) g (encode xs).length T)
  peak : y.state.peak ≤ s.peak + 2 * (time w (s.pc+51) false xs.length k +
    BoolCall.time F (s.pc+51) g (encode xs).length T)

structure Decision (w : Window) (H G : Program) (F p T k : ℕ) (s : State) (xs : List ℤ)
    (μ : PMF (Exit Bool)) : Prop where
  physical : Segment H s (ticks false xs.length k + BoolCall.steps (encode xs).length T) μ
  law : μ.map Exit.value = Vote.trialBit G (encode xs) T
  register : μ.map Verdict.registerBit = Vote.trialBit G (encode xs) T
  valid : ∀ y ∈ μ.support, DecisionEnd w F p G.length T k s xs y

variable {w : Window} {H G : Program} {s : State} {a p k F T : ℕ} {xs : List ℤ}
  {μ : PMF (Exit Bool)}

/-- No premise about a bit buffer is needed on entry. -/
theorem stream_call (layout : Layout w false a p xs.length k)
    (input : Input s.mem a p xs) (wide : Widths xs k) (width : k ≤ w.width)
    (call : Caller F p s) (space : p+capacity false xs.length k ≤ F)
    (here : At H s.pc (boolCode s.pc G))
    {total correct : Memory → Prop} (spec : Spec.Trial G (encode xs) T total correct) :
    ∃ μ, Decision w H G F p T k s xs μ := by
  unfold boolCode at here
  obtain ⟨u, h, st, _, _⟩ := stream_start layout input wide width call space here.left
  have pc : u.pc = s.pc+51 := h.pc
  have next : Guest.Placed H u.pc (BoolCall.code u.pc G) := by
    rw [pc]
    have placed := here.right
    rw [code_length] at placed
    exact placed
  obtain ⟨ν, tail⟩ := BoolCall.call next st spec
  refine ⟨ν.map (Exit.after (cost false xs)), ?_, ?_, ?_, ?_⟩
  · exact (h.prepend tail.physical).weaken (Nat.add_le_add_right (wide.cost_le false) _)
  · rw [PMF.map_comp]
    exact tail.law
  · rw [PMF.map_comp]
    exact tail.answer
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    have out := tail.valid y hy
    obtain ⟨time1, peak1⟩ := h.bounds (L := s.pc+51) le_rfl wide call.well
    have time2 := out.timeBound
    have peak2 := out.peakBound
    rw [pc] at time2 peak2
    refine ⟨out.live, out.well, ?_, out.bit, out.clean, ?_, ?_, ?_, ?_⟩
    · change y.state.pc = _
      rw [out.next, pc]
      omega
    · exact fun i hi => (out.saved i hi).trans (h.result.read i hi)
    · exact fun i hi ok outside => (out.frame i hi ok).trans (h.result.frame i outside)
    · change y.state.time ≤ _
      omega
    · change y.state.peak ≤ _
      omega

theorem Decision.mass (h : Decision w H G F p T k s xs μ) (b : Bool) :
    μ.toOuterMeasure {y | DecisionEnd w F p G.length T k s xs y ∧
      y.state.mem 229 = Verdict.word b} = Vote.trialBit G (encode xs) T b := by
  rw [← h.law, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  apply PMF.toOuterMeasure_apply_eq_of_inter_support_eq
  ext y
  constructor
  · rintro ⟨⟨ok, bit⟩, hy⟩
    exact ⟨Verdict.word_injective (ok.bit.symm.trans bit), hy⟩
  · rintro ⟨eq, hy⟩
    have ok := h.valid y hy
    exact ⟨⟨ok, ok.bit.trans (congrArg Verdict.word eq)⟩, hy⟩

/-- One public triangle trial, starting with just resident integer fields.
The uniform guest bound is unchanged. The additional host work is included
in the segment and in the time and peak bounds of every return. -/
theorem zwt_call {δ : ℝ} (hz : Spec.Triangle G δ) :
    ∃ (τ : ℕ → ℕ) (K : ℕ), 0 < K ∧
      (∀ n : ℕ, 2 ≤ n → (τ n : ℝ) ≤ K * (n : ℝ)^((3 : ℝ)-δ)) ∧
      ∀ (n : ℕ) (A B C : Spec.Edge n), 2 ≤ n →
        Spec.Bounded A → Spec.Bounded B → Spec.Bounded C →
        ∃ b : Bool, (b = true ↔ Spec.Zero A B C) ∧
          ∀ (w : Window) (H : Program) (s : State) (F a p : ℕ),
            Layout w false a p (zwtCount n) (zwtWidth n) →
            Input s.mem a p (zwtFields A B C) → zwtWidth n ≤ w.width → Caller F p s →
            p+capacity false (zwtCount n) (zwtWidth n) ≤ F → At H s.pc (boolCode s.pc G) →
            ∃ μ, Decision w H G F p (τ n) (zwtWidth n) s (zwtFields A B C) μ ∧
              (2 : ℝ≥0∞)/3 ≤ μ.toOuterMeasure
                {y | DecisionEnd w F p G.length (τ n) (zwtWidth n) s (zwtFields A B C) y ∧
                  y.state.mem 229 = Verdict.word b} := by
  obtain ⟨τ,K,pos,rate,_,cert⟩ := Vote.triangle_uniform hz
  refine ⟨τ,K,pos,rate,?_⟩
  intro n A B C hn ha hb hc
  obtain ⟨b, truth, ver⟩ := cert n A B C hn ha hb hc
  refine ⟨b, truth, ?_⟩
  intro w H s F a p layout input width call space here
  rw [← zwt_length A B C] at layout space
  obtain ⟨μ, h⟩ := stream_call layout input (zwt_widths ha hb hc) width call space here ver.trial
  refine ⟨μ, h, ?_⟩
  rw [h.mass]
  exact Vote.trialBit_success ver.trial

end CVPRelease.OutStream

#print axioms CVPRelease.OutStream.boolCode
#print axioms CVPRelease.OutStream.stream_call
#print axioms CVPRelease.OutStream.zwt_call
