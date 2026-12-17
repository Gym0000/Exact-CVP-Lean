import ExactCVP.ReleaseRepeatText

/-!
# Invariant at the physical countdown test

Only the tally, countdown and guest scratch registers can differ at a
checkpoint. In particular, cleanup of the high bank is used to prove a
frame on the entire address space between two checkpoints.
-/
namespace CVPRelease.Repeat

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open RSA.RAM.Lib RSA.RAM.Lib.Compose Guest CVPRelease.Flow

def scratch : Finset ℕ := {216, 217} ∪ rg 221 19

@[simp] theorem mem_scratch {a : ℕ} :
    a ∈ scratch ↔ (a = 216 ∨ a = 217) ∨ (221 ≤ a ∧ a < 240) := by
  simp only [scratch, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_rg]

def entryCost (pc n L : ℕ) := setupCost L + (9 + addressBits (testPC pc n) + 1)

def beforeCost (pc p r : ℕ) :=
  (9 + addressBits (pc+5) + addressBits r) + (25 + addressBits p)

/-- There are r calls left. The tally fits in the number of completed calls. -/
structure Ready (pc n F p L r c : ℕ) (s : State) (x : List Bool) : Prop
    extends Start F p L s x where
  test : s.pc = testPC pc n
  count : s.mem 216 = c
  left : s.mem 217 = r
  zero : s.mem 221 = 0
  one : s.mem 222 = 1
  bound : c + r ≤ L

variable {H G : Program} {pc n F p L r c T k price : ℕ} {x : List Bool}
    {s u t : State} {E : Finset ℕ} {y : Exit Bool}

theorem well_path (h : Clear.Path H s t k price E) (wf : WellFormed s) : WellFormed t :=
  Verdict.run_wellFormed H k wf (by rw [h.run_eq, PMF.mem_support_pure_iff])

theorem Start.transfer (st : Start F p L s x) (live : t.halted = false) (wf : WellFormed t)
    (fr : SameOutside scratch s.mem t.mem) : Start F p L t x := by
  have hp := st.low
  have hf := st.high
  refine ⟨live, wf, (fr 220 (by simp)).trans st.bank, (fr 219 (by simp)).trans st.ptr,
    (fr 218 (by simp)).trans st.rounds, hp, st.fits, ?_, ?_, ?_⟩
  · exact (fr p (by rw [mem_scratch]; omega)).trans st.header
  · intro i
    exact (fr _ (by rw [mem_scratch]; omega)).trans (st.tags i)
  · intro a ha
    exact (fr a (by rw [mem_scratch]; omega)).trans (st.clean a ha)

/-- Initialize from arbitrary scratch contents. The initial jump and all
later back edges land at the very same two sites for every host placement. -/
theorem enter (pl : Layout H G s.pc) (st : Start F p L s x) :
    ∃ t, Clear.Path H s t 5 (entryCost s.pc G.length L) {216,217,221,222} ∧
      Ready s.pc G.length F p L L 0 t x := by
  obtain ⟨v, first, pos, ⟨a,b,d,e⟩, _⟩ := (setup_runs st.rounds).exec (H := H) st.live pl.initAt
  let q := testPC s.pc G.length
  have jump : Clear.Path H v (testState 222 q v) 1 (9 + addressBits q + 1)
      {216,217,221,222} :=
    Clear.Path.jump (value := 1) first.live (by rw [pos]; exact pl.enter) e
  have path := first.join jump
  have init := st.transfer path.live (well_path path st.well)
    (path.frame.mono (by intro i hi; simp at hi; rw [mem_scratch]; omega))
  exact ⟨_, path, init, by simp [testState_pc, e, q], a, b, d, e, by omega⟩

/-- The actual guard and pointer refresh immediately before the call. -/
structure Before (H : Program) (pc F p r : ℕ) (s u : State) (x : List Bool) : Prop where
  path : Clear.Path H s u 2 (beforeCost pc p r) {228}
  pc_eq : u.pc = callPC pc
  start : BoolCall.Start F p u x

theorem prepare (pl : Layout H G pc) (h : Ready pc G.length F p L (r+1) c s x) :
    ∃ u, Before H pc F p (r+1) s u x := by
  let v := testState 217 (pc+5) s
  have guard : Clear.Path H s v 1 (9 + addressBits (pc+5) + addressBits (r+1)) {228} :=
    Clear.Path.jump h.live (by rw [h.test]; exact pl.test) h.left
  have pos : v.pc = pc+5 := by
    rw [show v = testState 217 (pc+5) s from rfl, testState_pc, h.left, ite_eq_left (by omega)]
  have ptr : v.mem 219 = p := h.ptr
  have zero : v.mem 221 = 0 := h.zero
  obtain ⟨u, cp, pos', value, _⟩ := (reload_runs ptr zero).exec (H := H) (s := v)
    guard.live (by rw [pos]; exact pl.copyAt)
  have path := guard.join cp
  have st := h.toStart.transfer path.live (well_path path h.well)
    (path.frame.mono (by simp))
  exact ⟨u, path, by rw [pos', pos]; rfl, st.live, st.well, st.bank, value, st.high, st.low,
    st.fits, st.header, st.tags, st.clean⟩

/-- Both endpoints have a clean bank. This extends the call's low frame
to all addresses, including the two persistent counters and register 220. -/
theorem call_frame (st : BoolCall.Start F p u x) (out : BoolCall.End F p n T u x y) :
    SameOutside (rg 221 19) u.mem y.state.mem := by
  intro i hi
  rw [mem_rg] at hi
  by_cases lo : i < F
  · by_cases base : i = 220
    · subst i
      exact out.regs.1.trans st.bank.symm
    · exact out.frame i lo (by omega)
  · exact (out.clean i (by omega)).trans (st.clean i (by omega)).symm

/-- Return to the test without touching the answer until it has been counted. -/
theorem advance (pl : Layout H G pc) (h : Ready pc G.length F p L (r+1) c s x)
    (pre : Before H pc F p (r+1) s u x) (out : BoolCall.End F p G.length T u x y) :
    ∃ t, Clear.Path H y.state t 2 (updateCost c (r+1) y.value) {216,217} ∧
      Ready pc G.length F p L r (Vote.addVote c y.value) t x ∧
      SameOutside scratch s.mem t.mem := by
  have fr := pre.path.frame.union_trans (call_frame pre.start out)
  have count := (fr 216 (by simp)).trans h.count
  have left := (fr 217 (by simp)).trans h.left
  have pos : y.state.pc = postPC pc G.length := by rw [out.next, pre.pc_eq]; rfl
  obtain ⟨t, path, pos', ⟨a,b⟩, same⟩ :=
    (update_runs count left out.regs.2.2 out.bit).exec (H := H) (s := y.state)
      out.live (by rw [pos]; exact pl.countAt)
  have kept : SameOutside scratch s.mem t.mem := by
    apply (fr.union_trans same).mono
    intro i hi
    simp only [Finset.mem_union, Finset.mem_singleton, mem_rg, Finset.mem_insert] at hi
    rw [mem_scratch]
    omega
  have st := h.toStart.transfer path.live (well_path path out.well) kept
  refine ⟨t, path, ⟨st, by rw [pos', pos]; rfl, a, b, (same 221 (by simp)).trans out.regs.2.1,
    (same 222 (by simp)).trans out.regs.2.2, ?_⟩, kept⟩
  have hb := h.bound
  have hv : y.value.toNat ≤ 1 := by cases y.value <;> decide
  unfold Vote.addVote
  omega

#print axioms enter
#print axioms prepare
#print axioms advance

end CVPRelease.Repeat
