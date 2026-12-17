import ExactCVP.ReleaseRepeatRound

/-!
# Strict majority on the fixed RAM

The comparison is signed. The positive branch skips the last instruction,
so it consumes one fewer tick and exactly nine fewer units of constant
instruction cost. The nonpositive branch includes zero and the empty vote.
-/
namespace CVPRelease.Repeat

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered (test_run)
open RSA.RAM.Lib RSA.RAM.Lib.Compose Guest

def finishTicks (L c : ℕ) : ℕ := if Vote.majority L c then 5 else 6

def comparePathCost (pc n L c : ℕ) : ℕ :=
  (9 + addressBits (pc+5) + 0) + compareCost L c +
    (9 + addressBits (endPC pc n) + bits (margin L c))

def finishCost (pc n L c : ℕ) : ℕ :=
  if Vote.majority L c then comparePathCost pc n L c else comparePathCost pc n L c + 9

structure Finish (H : Program) (pc n L c : ℕ) (s t : State) : Prop where
  path : Clear.Path H s t (finishTicks L c) (finishCost pc n L c) {223,229}
  next : t.pc = endPC pc n
  bit : t.mem 229 = Verdict.word (Vote.majority L c)
  diff : t.mem 223 = margin L c

variable {H G : Program} {pc n F p L c dst : ℕ} {x : List Bool} {s t : State}

theorem majority_iff (L c : ℕ) : Vote.majority L c = true ↔ 0 < margin L c := by
  simp only [Vote.majority, decide_eq_true_eq, margin]
  omega

theorem finishTicks_le (L c : ℕ) : finishTicks L c ≤ 6 := by
  unfold finishTicks
  split <;> decide

/-- The last branch is a signed test, including when the margin is negative. -/
theorem signed_test (live : s.halted = false) (fetch : H[s.pc]? = some (.jmpPos 223 dst)) :
    Clear.Path H s (testState 223 dst s) 1
      (9 + addressBits dst + bits (s.mem 223)) {223,229} := by
  refine ⟨test_run live fetch, rfl, rfl, ?_⟩
  intro j hj v hv _ op opAt a hit
  obtain rfl := Nat.lt_one_iff.mp hj
  obtain rfl := (PMF.mem_support_pure_iff ..).mp hv
  obtain rfl := Option.some.inj (opAt.symm.trans fetch)
  cases hit

theorem finish (pl : Layout H G pc) (h : Ready pc G.length F p L 0 c s x) :
    ∃ t, Finish H pc G.length L c s t := by
  let v := testState 217 (pc+5) s
  have guard : Clear.Path H s v 1 (9 + addressBits (pc+5) + 0) {223,229} :=
    Clear.Path.jump (value := 0) h.live (by rw [h.test]; exact pl.test) h.left
  have vp : v.pc = testPC pc G.length + 1 := by simp [v, testState_pc, h.left, h.test]
  have cnt : v.mem 216 = c := h.count
  have rounds : v.mem 218 = L := h.rounds
  obtain ⟨u, first, pos, ⟨diff,one⟩, _⟩ :=
    (compare_runs cnt rounds).exec (H := H) (s := v)
      guard.live (by rw [vp]; exact pl.compareAt)
  have up : u.pc = testPC pc G.length + 4 := by rw [pos, vp]; rfl
  let z := testState 223 (endPC pc G.length) u
  have last := signed_test (H := H) (dst := endPC pc G.length) first.live
    (by rw [up]; exact pl.branch)
  rw [diff] at last
  have path : Clear.Path H s z 5 (comparePathCost pc G.length L c) {223,229} :=
    (guard.join first).join last
  by_cases posMargin : 0 < margin L c
  · have yes := (majority_iff L c).mpr posMargin
    refine ⟨z, ?_, ?_, ?_, diff⟩
    · rw [finishTicks, finishCost, yes, ite_eq_left rfl, ite_eq_left rfl]
      exact path
    · simp [z, testState_pc, diff, posMargin]
    · rw [yes]
      exact one
  · have no := Bool.eq_false_of_not_eq_true (mt (majority_iff L c).mp posMargin)
    have zp : z.pc = testPC pc G.length + 5 := by simp [z, testState_pc, diff, posMargin, up]
    obtain ⟨t, clear, out, bit, same⟩ := (reject_runs z.mem).exec (H := H) (s := z)
      path.live (by rw [zp]; exact pl.clearAt)
    refine ⟨t, ?_, ?_, ?_, (same 223 (by simp)).trans diff⟩
    · simp only [finishTicks, finishCost, no, Bool.false_eq_true, ↓reduceIte]
      exact path.join (clear.enlarge (by simp))
    · rw [out, zp]
      rfl
    · rw [no]
      exact bit

theorem Finish.same (h : Finish H pc n L c s t) : SameOutside scratch s.mem t.mem := by
  apply h.path.frame.mono
  intro i hi
  simp at hi
  rw [mem_scratch]
  omega

/-- The comparison preserves the count and the guest ABI, so the result
can be inspected or another certified call can immediately follow. -/
theorem Finish.preserve (h : Finish H pc n L c s t) (ready : Ready pc n F p L 0 c s x) :
    Start F p L t x ∧ t.mem 216 = c ∧ t.mem 217 = 0 ∧ Regs F 0 t.mem := by
  have st := ready.toStart.transfer h.path.live (well_path h.path ready.well) h.same
  have fr := h.path.frame
  exact ⟨st, (fr 216 (by simp)).trans ready.count, (fr 217 (by simp)).trans ready.left,
    st.bank, (fr 221 (by simp)).trans ready.zero, (fr 222 (by simp)).trans ready.one⟩

#print axioms finish
#print axioms Finish.preserve

end CVPRelease.Repeat
