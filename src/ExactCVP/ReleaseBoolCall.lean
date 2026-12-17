import ExactCVP.ReleaseLink
import ExactCVP.ReleasePrefixFlow
import ExactCVP.ReleaseInstall
import ExactCVP.ReleaseVerdict

/-!
# A physically returning call to an arbitrary stand-alone decision solver

The caller supplies the header and tags below F. The guest has its own
logical zero-initialized memory. The host gets back a Boolean in 229, a
preserved input and a clean high bank. Every branch uses the same code.
-/
namespace CVPRelease.BoolCall
open LinftySVP.Algorithm CVPRelease.Guest CVPRelease.Flow CVPRelease.Simulation
open scoped ENNReal

def code (pc : ℕ) (G : Program) : Program :=
  Install.code pc ++ Compile.program (pc+15) G ++ Verdict.code (boundary (pc+15) G.length)

theorem size (pc : ℕ) (G : Program) : (code pc G).length = 42+16*G.length := by
  have first : (Install.code pc).length = 15 := rfl
  rw [code, List.length_append, List.length_append, first, Compile.program_size, Verdict.code_length]
  omega

def steps (l T : ℕ) : ℕ := Install.ticks (l+1) + Verdict.fuel (l+1) T

def time (F pc n l T : ℕ) : ℕ :=
  308*(l+1)*(1+addressBits F+addressBits pc) +
    Verdict.allowance F (pc+15) n T (List.range (l+1))

structure Start (F p : ℕ) (s : State) (x : List Bool) : Prop where
  live : s.halted = false
  well : WellFormed s
  bank : s.mem 220 = F
  ptr : s.mem 228 = p
  high : 257 ≤ F
  low : 257 ≤ p
  fits : p+1+x.length ≤ F
  header : s.mem p = (x.length:ℤ)
  tags : Pilot.B.Tagged s.mem (p+1) x
  clean : Clean F s.mem

structure End (F p n T : ℕ) (s : State) (x : List Bool) (y : Exit Bool) : Prop where
  live : y.state.halted = false
  next : y.state.pc = s.pc + (42+16*n)
  well : WellFormed y.state
  bit : y.state.mem 229 = Verdict.word y.value
  regs : Regs F 0 y.state.mem
  clean : Clean F y.state.mem
  frame : Frame F s.mem y.state.mem
  saved : ∀ i ≤ x.length, y.state.mem (p+i) = s.mem (p+i)
  timeBound : y.state.time ≤ s.time + time F s.pc n x.length T
  peakBound : y.state.peak ≤ s.peak + 2 * time F s.pc n x.length T

structure Run (H G : Program) (F p : ℕ) (s : State) (x : List Bool) (T : ℕ)
    (μ : PMF (Exit Bool)) : Prop where
  physical : Segment H s (steps x.length T) μ
  law : μ.map Exit.value = Vote.trialBit G x T
  answer : μ.map Verdict.registerBit = Vote.trialBit G x T
  valid : ∀ y ∈ μ.support, End F p G.length T s x y

variable {H G : Program} {F p T : ℕ} {s : State} {x : List Bool} {μ : PMF (Exit Bool)}

theorem parts (pl : Placed H s.pc (code s.pc G)) :
    Placed H s.pc (Install.code s.pc) ∧
    Placed H (s.pc+15) (Compile.program (s.pc+15) G) ∧
    Placed H (boundary (s.pc+15) G.length) (Verdict.code (boundary (s.pc+15) G.length)) := by
  unfold code at pl
  have head := Compile.placed_left pl
  refine ⟨Compile.placed_left head, Compile.placed_right head, ?_⟩
  have tail := Compile.placed_right pl
  rw [List.length_append, Compile.program_size,
    show (Install.code s.pc).length = 15 from rfl, ← Nat.add_assoc] at tail
  exact tail

theorem call (pl : Placed H s.pc (code s.pc G)) (st : Start F p s x)
    {total correct : Memory → Prop} (spec : Spec.Trial G x T total correct) :
    ∃ μ, Run H G F p s x T μ := by
  obtain ⟨first, prog, last⟩ := parts pl
  obtain ⟨t, ht⟩ := Install.install first st.live st.well st.bank st.ptr st.high st.low st.fits
    st.header st.tags st.clean
  obtain ⟨ν,hν⟩ := Verdict.invoke_verdict (Link.one prog) ht.entry spec last
  let k := Install.ticks (x.length+1)
  refine ⟨ν.map (Exit.after k), ?_, ?_, ?_, ?_⟩
  · have ph := hν.physical.prepend ht.run_eq
    rw [List.length_range] at ph
    exact ph
  · rw [PMF.map_comp]
    exact hν.exactLaw
  · rw [PMF.map_comp]
    exact hν.registerLaw
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    have tail := hν.returned y hy
    have frame := ht.frame.trans tail.frame
    have total : y.state.time ≤ s.time + time F s.pc G.length x.length T := by
      unfold time
      exact tail.time.trans ((Nat.add_le_add_right ht.time _).trans_eq (Nat.add_assoc ..))
    refine ⟨tail.live, ?_, tail.well, tail.answer, tail.regs, tail.clean, frame, ?_, total, ?_⟩
    · change y.state.pc = _
      rw [tail.next, Verdict.code_length, boundary, stride]
      omega
    · intro i hi
      have := st.low
      have := st.fits
      exact frame _ (by omega) (by omega)
    · have head := ht.peak
      have upper := ht.time
      have endp := tail.peak
      change y.state.peak ≤ _
      unfold time
      omega

theorem Run.mass (h : Run H G F p s x T μ) (b : Bool) :
    μ.toOuterMeasure {y | End F p G.length T s x y ∧ y.state.mem 229 = Verdict.word b} =
      Vote.trialBit G x T b := by
  rw [← h.law, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  apply PMF.toOuterMeasure_apply_eq_of_inter_support_eq
  ext y
  constructor
  · rintro ⟨⟨ok, bit⟩, hy⟩
    exact ⟨Verdict.word_injective (ok.bit.symm.trans bit),hy⟩
  · rintro ⟨eq, hy⟩
    have ok := h.valid y hy
    exact ⟨⟨ok,ok.bit.trans (congrArg Verdict.word eq)⟩,hy⟩

/-- No calling convention or correctness property beyond the two-sided
stand-alone decision specification is imposed on the guest. -/
theorem triangle {δ : ℝ} (hz : Spec.Triangle G δ) :
    ∃ (τ : ℕ → ℕ) (K : ℕ), 0 < K ∧
      (∀ n : ℕ, 2 ≤ n → (τ n:ℝ) ≤ K * (n:ℝ)^((3:ℝ)-δ)) ∧
      ∀ (n : ℕ) (A B C : Spec.Edge n), 2 ≤ n →
        Spec.Bounded A → Spec.Bounded B → Spec.Bounded C →
        ∃ b : Bool, (b = true ↔ Spec.Zero A B C) ∧
          ∀ (H : Program) (s : State) (F p : ℕ),
            Placed H s.pc (code s.pc G) → Start F p s (Spec.zwtBits A B C) →
            ∃ μ, Run H G F p s (Spec.zwtBits A B C) (τ n) μ ∧
              (2:ℝ≥0∞)/3 ≤ μ.toOuterMeasure
                {y | End F p G.length (τ n) s (Spec.zwtBits A B C) y ∧
                  y.state.mem 229 = Verdict.word b} := by
  obtain ⟨τ,K,pos,rate,_,cert⟩ := Vote.triangle_uniform hz
  refine ⟨τ,K,pos,rate,?_⟩
  intro n A B C hn ha hb hc
  obtain ⟨b,truth,ver⟩ := cert n A B C hn ha hb hc
  refine ⟨b,truth,?_⟩
  intro H s F p pl start
  obtain ⟨μ,h⟩ := call pl start ver.trial
  refine ⟨μ,h,?_⟩
  rw [h.mass]
  exact Vote.trialBit_success ver.trial

end CVPRelease.BoolCall
