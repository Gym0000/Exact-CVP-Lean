import ExactCVP.ReleaseTagsVector

/-!
# A physically returning vector call with checked tags

The additional fuel is bounded by the public capacity. On each return,
the actual gate uses the copied length and guest space. The pushforward
on guest states is exactly the original stand-alone law.
-/

namespace CVPRelease.Tags

open Guest CVPRelease.Flow Simulation
open LinftySVP.Algorithm (Program Memory State run run_add execute space addressBits WellFormed
  peak_le_initial_plus_twice_elapsed init init_wellFormed loadBits)
open scoped ENNReal

variable {H G : Program} {s t : State} {F p out pc cap j T n : ℕ} {x : List Bool}
  {total correct : Memory → Prop} {μ ν : PMF (Exit Mark)} {y : Exit Mark} {g : Memory}

def allowance (F pc cap T : ℕ) : ℕ :=
  275 * ((1+cap) * (1 + addressBits F + addressBits pc)) + 6 * T

def ticks (l T : ℕ) := VectorCall.ticks l T + steps (ShortBits.cap l)

def price (F p pc size l T : ℕ) :=
  VectorCall.price F p pc size l T + allowance F (gatePC pc size) (ShortBits.cap l) T

theorem count_le (cap j : ℕ) (g : Memory) : count cap j g ≤ cap :=
  (Export.copied_le cap j (g 0)).trans (min_le_left ..)

theorem gate_fuel (cap j : ℕ) (g : Memory) : steps (count cap j g) ≤ steps cap := by
  have := count_le cap j g
  rw [steps_eq, steps_eq]
  omega

theorem gate_budget (bound : space g ≤ T) (F pc cap j : ℕ) :
    budget F pc (count cap j g) g ≤ allowance F pc cap T := by
  have mul := Nat.mul_le_mul_right (1 + addressBits F + addressBits pc)
    (Nat.add_le_add_left (count_le cap j g) 1)
  unfold budget allowance
  omega

/-- A physical exit from the combined program. The witness in gate is
the actual pre-scan memory and PC. The machine need not know the mark. -/
structure Delivered (H : Program) (F p out size T : ℕ) (s : State)
    (x : List Bool) (y : Exit Mark) : Prop where
  live : y.state.halted = false
  next : y.state.pc = s.pc + (70+16*size)
  well : WellFormed y.state
  gate : ∃ v, Returned H F out (gatePC s.pc size) (ShortBits.cap x.length)
    y.value.journal.length y.value.guest.mem v y.state
  result : Export.Result out (ShortBits.cap x.length) y.value.journal.length
    y.value.guest.mem y.state.mem
  regs : Regs F 0 y.state.mem
  clean : Clean F y.state.mem
  frame : ∀ i < F, i ≠ 217 → (i < 220 ∨ 240 ≤ i) →
    (i < out ∨ out + ShortBits.cap x.length < i) → y.state.mem i = s.mem i
  input : ∀ i ≤ x.length, y.state.mem (p+i) = s.mem (p+i)
  elapsed : y.state.time ≤ s.time + price F p s.pc size x.length T
  peak : y.state.peak ≤ s.peak + 2 * price F p s.pc size x.length T

structure Run (H G : Program) (F p out : ℕ) (s : State) (x : List Bool) (T : ℕ)
    (ν : PMF (Exit Mark)) : Prop where
  physical : Segment H s (ticks x.length T) ν
  exactLaw : ν.map result = execute G x (T+1)
  valid : ∀ y ∈ ν.support, Delivered H F p out G.length T s x y
  ready : ∀ y ∈ ν.support, ∀ xs, Spec.Stores y.value.guest.mem (true :: xs) →
    (true :: xs).length ≤ ShortBits.cap x.length → Ready out y.state.mem xs

/-- The installation coverage bound is internal to the vector call. For
this composed program a true-prefixed guest stream only needs to fit. -/
theorem Run.accept_iff (r : Run H G F p out s x T ν) (hy : y ∈ ν.support) :
    y.state.mem 225 = 1 ↔ ∃ xs, Spec.Stores y.value.guest.mem (true :: xs) ∧
      (true :: xs).length ≤ ShortBits.cap x.length := by
  obtain ⟨_, gate⟩ := (r.valid y hy).gate
  constructor
  · intro h
    obtain ⟨xs, stored, fits, _⟩ := gate.guest_iff.mp h
    exact ⟨xs, stored, fits⟩
  · rintro ⟨xs, stored, fits⟩
    exact (r.ready y hy xs stored fits).accepted

theorem Run.answer (r : Run H G F p out s x T ν) (hy : y ∈ ν.support) {z : Spec.Coeff n}
    (stored : Spec.Stores y.value.guest.mem (Spec.answer z))
    (fits : (Spec.answer z).length ≤ ShortBits.cap x.length) :
    Ready out y.state.mem (CVPBase.Encoding.encode (List.ofFn z)) :=
  r.ready y hy _ stored fits

theorem deliver (st : VectorCall.Start F p out s x) (r : VectorCall.Run H G F p out s x T μ)
    (sol : Spec.Trial G x T total correct) (hy : y ∈ μ.support)
    (gate : Returned H F out (gatePC s.pc G.length) (ShortBits.cap x.length)
      y.value.journal.length y.value.guest.mem y.state t) (k : ℕ) :
    Delivered H F p out G.length T s x ⟨y.value, t, k⟩ := by
  have ret := r.valid y hy
  have time := gate.time
  have lim := gate_budget (trial_space r sol hy) F (gatePC s.pc G.length)
    (ShortBits.cap x.length) y.value.journal.length
  have upper := ret.elapsed
  obtain ⟨well, peak⟩ := gate.toRaw.well_peak ret.well
  have old := ret.peak
  have save := gate.saved
  refine ⟨gate.path.live, ?_, well, ⟨y.state, gate⟩, gate.result, ?_, gate.clean, ?_, ?_, ?_, ?_⟩
  · change t.pc = _
    rw [gate.stop, code_length, gatePC]
    omega
  · exact ⟨gate.base, (save.below _ (by decide)).trans ret.regs.2.1,
      (save.below _ (by decide)).trans ret.regs.2.2⟩
  · intro i hi hs ho away
    exact (save.frame i hi ho).trans (ret.frame i hi hs ho away)
  · intro i hi
    have low := st.low
    exact (save.above _ (by omega)).trans (ret.input i hi)
  · change t.time ≤ _
    unfold price
    omega
  · change t.peak ≤ _
    unfold price
    omega

/-- Compose a deterministic, outcome-dependent number of steps after
the random call. Witness selection is only for the law on return states. -/
theorem continue_call (st : VectorCall.Start F p out s x) (r : VectorCall.Run H G F p out s x T μ)
    (sol : Spec.Trial G x T total correct)
    (pl : Placed H (gatePC s.pc G.length) (code (gatePC s.pc G.length)))
    (limit : ∀ y ∈ μ.support, y.state.mem 217 = (ShortBits.cap x.length : ℤ)) :
    ∃ ν, Run H G F p out s x T ν := by
  classical
  have all (y : Exit Mark) : ∃ t, y ∈ μ.support →
      Returned H F out (gatePC s.pc G.length) (ShortBits.cap x.length)
        y.value.journal.length y.value.guest.mem y.state t := by
    by_cases hy : y ∈ μ.support
    · obtain ⟨t, gate⟩ := after_vector st r pl hy (limit y hy)
      exact ⟨t, fun _ => gate⟩
    · exact ⟨y.state, fun h => (hy h).elim⟩
  choose final spec using all
  let cost := fun y : Exit Mark =>
    steps (count (ShortBits.cap x.length) y.value.journal.length y.value.guest.mem)
  let exit := fun y : Exit Mark => Exit.mk y.value (final y) (y.ticks + cost y)
  have phys : Segment H s (ticks x.length T) (μ.map exit) := by
    apply Export.continue_segment r.physical final cost
    exact fun y hy => ⟨(spec y hy).path.run_eq, gate_fuel ..⟩
  refine ⟨μ.map exit, phys, ?_, ?_, ?_⟩
  · rw [PMF.map_comp]
    exact r.exactLaw
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    exact deliver st r sol hy (spec y hy) _
  · intro z hz xs stored fits
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    have gate := spec y hy
    obtain ⟨auth, here⟩ := r.copied y hy _ stored fits
    apply gate.toRaw.ready auth
    rw [gate.saved.view]
    exact here

theorem call (pl : Placed H s.pc (callCode s.pc G)) (st : VectorCall.Start F p out s x)
    (sol : Spec.Trial G x T total correct) :
    ∃ ν, Run H G F p out s x T ν := by
  obtain ⟨first, suffix⟩ := parts pl
  obtain ⟨μ, r, limit⟩ := vector_with_capacity first st sol
  exact continue_call st r sol suffix limit

/-- The event mentions only the checked physical outputs and the
mathematical shortest-vector predicate. It applies also to guests whose
unsuccessful executions return arbitrarily malformed signed words. -/
theorem svp {ρ : ℝ} (hs : Spec.ExactSVP G ρ) :
    ∃ τ, CVP.Parameters.HasRate τ ρ ∧
      ∀ (m n : ℕ) (A : Spec.Basis m n), 0 < n → LinearIndependent ℚ A.col →
      ∀ (H : Program) (s : State) (F p out : ℕ),
        Placed H s.pc (callCode s.pc G) → VectorCall.Start F p out s (Spec.svpBits A) →
        ∃ ν, Run H G F p out s (Spec.svpBits A) (τ n (Spec.svpBits A).length) ν ∧
          (2 : ℝ≥0∞)/3 ≤ ν.toOuterMeasure {y | ∃ z, Spec.Shortest A z ∧
            Ready out y.state.mem (CVPBase.Encoding.encode (List.ofFn z))} := by
  obtain ⟨τ, rate, solve⟩ := hs
  refine ⟨τ, rate, ?_⟩
  intro m n A hn ha H s F p out pl st
  have trial := solve m n A hn ha
  obtain ⟨ν, r⟩ := call pl st trial
  refine ⟨ν, r, ?_⟩
  have success := trial.2
  rw [← r.exactLaw, PMF.toOuterMeasure_map_apply] at success
  apply success.trans
  apply ν.toOuterMeasure_mono
  rintro y ⟨⟨z, stored, best⟩, hy⟩
  exact ⟨z, best, r.answer hy stored (ShortBits.shortest_answer_length A ha best)⟩

#print axioms Run.accept_iff
#print axioms call
#print axioms svp

end CVPRelease.Tags
