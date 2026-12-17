import ExactCVP.ReleaseClipRAMLayout

/-! # Signed comparison and the two physical continuations -/

namespace CVPRelease.ClipRAM

open LinftySVP.Algorithm (bits addressBits Memory Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun)

open Chunks (blockLog indirect)
open Edge (Observed Log loopLog)
open ScoreRAM (Traced)

variable {W : Window} {s y : Memory} {p q r m n u w : ℕ} {e : ℤ}
  {A : Spec.Basis m n} {X : IntTable m n} {z : Spec.Coeff n}

def branchLog (r n : ℕ) (keep : Bool) : Log :=
  if keep then [none,none,none] else [none] ++ zeroLog r n

theorem compare_exact (room : 256 < W.hi)
    (score : s 220 = ScoreRAM.score X 0 z) (limit : s 221 = threshold e u)
    (hx : FitsTable w X) (hz : Fits w z) (he : bits e ≤ w)
    (wide : width w m n u ≤ (W.env 0).width) :
    ∃ a, Traced W (block compareOps) s a 1 {222} [none] ∧
      a 222 = ScoreRAM.score X 0 z - threshold e u ∧ bits (a 222) ≤ (W.env 0).width := by
  have ws := ScoreRAM.score_bits hx (fits_zero m w) hz
  have wt := threshold_bits he u
  have safe : safeBlock W compareOps s := by
    simp [compareOps, safeBlock, safeOp, Named.Op.lower, instruction, operands,
      memoryAddresses, score, limit]
    unfold width at wide
    omega
  have wr : writesIn {222} compareOps s := by
    simp [compareOps, writesIn, Named.Op.lower, writeAddress]
  have eq : evalBlock compareOps s 222 = ScoreRAM.score X 0 z - threshold e u := by
    simp [compareOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, score, limit]
  refine ⟨_, ⟨ExactRun.ofBlock _ safe wr, rfl, ?_⟩, eq, by
    rw [eq]; exact (diff_bits hx hz he u).trans wide⟩
  apply Observed.ops _ (by simp [compareOps, Named.Op.lower])
  simp [compareOps, blockLog, Named.Op.lower, instruction, indirect]

theorem branch_accept (room : 256 < W.hi) (off : ¬ 0 < s 222)
    (word : bits (s 222) ≤ (W.env 0).width) :
    Traced W branchText s (s.update ctl 1) 3 {256} [none,none,none] := by
  have no := Build.Trace.ifNonpos (r := ⟨222, by decide⟩) (a := rejectText) off room word
    (by decide : ctl ∈ ({256} : Finset ℕ)) (Build.Trace.skip W {256} s)
  refine ⟨⟨no.steps, no.frame, no.writes⟩, rfl, ?_⟩
  rintro P t rfl live code
  unfold branchText at code
  obtain ⟨head, _, back, _⟩ := Returning.if_parts code
  change P[t.pc]? = some (.jmpPos 222 (t.pc+0+3)) at head
  let x := testState 222 (t.pc+0+3) t
  have pc : x.pc = t.pc+1 := by
    simp [x, LinftySVP.Algorithm.Structured.testState_pc, off]
  have place : At P x.pc [.const ctl 1, .jmpPos ctl (t.pc+0+3+(lowered rejectText).size)] :=
    pc.symm ▸ back
  exact (Chunks.Follows.jump head).append (test_run live head)
    (Chunks.Follows.transfer (s := x) rfl place)

theorem branch_reject (high : 258 ≤ r) (last : r+n ≤ W.hi)
    (count : s 211 = (n : ℤ)) (ptr : s 214 = (r : ℤ))
    (on : 0 < s 222) (word : bits (s 222) ≤ (W.env 0).width) :
    ∃ a, Traced W branchText s a (1 + zeroTicks n) (zeroWrites r n)
      ([none] ++ zeroLog r n) ∧ RowAt a r (0 : Spec.Coeff n) := by
  obtain ⟨a, fill, zeros⟩ := zero_exact (len := 211) (dest := 214) high last
    (by decide) (by decide) count ptr
  have tr : Build.Trace W (zeroWrites r n) rejectText s a (zeroTicks n) :=
    ⟨fill.steps, fill.frame, fill.writes⟩
  have room : 256 < W.hi := by omega
  have yes := Build.Trace.ifPos (r := ⟨222, by decide⟩) (b := .skip) on room word tr
  refine ⟨a, ⟨⟨yes.steps, yes.frame, yes.writes⟩, ?_, ?_⟩, zeros⟩
  · rw [List.length_append, fill.length]; rfl
  rintro P t rfl live code
  unfold branchText at code
  obtain ⟨head, _, _, branch⟩ := Returning.if_parts code
  change P[t.pc]? = some (.jmpPos 222 (t.pc+0+3)) at head
  let x := testState 222 (t.pc+0+3) t
  have pc : x.pc = t.pc+0+3 := by
    simp [x, LinftySVP.Algorithm.Structured.testState_pc, on]
  have place : At P x.pc (fragment ctl (lowered rejectText) x.pc) := pc.symm ▸ branch
  exact (Chunks.Follows.jump head).append (test_run live head)
    (fill.accesses P x rfl rfl place)

theorem branch_exact (high : 258 ≤ r) (last : r+n ≤ W.hi)
    (count : s 211 = (n : ℤ)) (ptr : s 214 = (r : ℤ)) (row : RowAt s r z)
    (test : s 222 ≤ 0 ↔ Moves.inside A u z = true)
    (word : bits (s 222) ≤ (W.env 0).width) :
    ∃ a, Traced W branchText s a (branchTicks n (Moves.inside A u z)) (zeroWrites r n)
      (branchLog r n (Moves.inside A u z)) ∧ RowAt a r (Moves.clip A u z) := by
  by_cases keep : Moves.inside A u z = true
  · have off := not_lt.mpr (test.mpr keep)
    have path := branch_accept (by omega) off word
    have sub : ({256} : Finset ℕ) ⊆ zeroWrites r n :=
      Finset.singleton_subset_iff.mpr (Finset.mem_union_left _ (by decide))
    rw [Moves.clip, ite_eq_left keep, keep]
    refine ⟨_, path.enlarge sub, fun i => ?_⟩
    exact (path.frame _ (by rw [Finset.mem_singleton]; omega)).trans (row i)
  · have on := lt_of_not_ge (mt test.mp keep)
    rw [Moves.clip, ite_eq_right keep, branchTicks, branchLog, ite_eq_right keep, ite_eq_right keep]
    exact branch_reject high last count ptr on word

#print axioms branch_exact
#print axioms compare_exact
#print axioms branch_accept
#print axioms branch_reject

end CVPRelease.ClipRAM
