import ExactCVP.ReleaseCutGramLoop

/-!
# Intermediate states in the caller's image

Each breakpoint is at the same loop test in the same host program.
Its time in instructions is independent of the chosen later stopping
point. A path can be split here without resetting the clock or memory.
-/

namespace CVPRelease.CutGram

open LinftySVP.Algorithm (Memory State Program run run_add)
open LinftySVP.Algorithm.Structured (At fragment testState testState_pc transfer transfer_pc
  transfer_mem run_transfer)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open GramCore (Column Data)
open GramRAM

variable {W : Window} {s z : State} {P : Program} {p q m n w k i : ℕ}
  {A : Data m n} {t : Column m}

def headTicks (m n : ℕ) : ℕ → ℕ
  | 0 => copyTicks m n
  | i+1 => headTicks m n i + (1 + (stageTicks m (n-i) + 1) + 2)

/-- An exact split at any visit, up to and including the failed test. -/
theorem head_add_tail (m : ℕ) (hi : i ≤ k) (hk : k ≤ n) :
    headTicks m n i + loopTicks m (n-k) (k-i) = ticks m n k := by
  suffices h : ∀ l j, j+l = k →
      headTicks m n j + loopTicks m (n-k) l = headTicks m n k + 3 from
    (h _ _ (Nat.add_sub_of_le hi)).trans (h k 0 (Nat.zero_add _)).symm
  intro l
  induction l with
  | zero =>
    intro j eq
    rw [Nat.add_zero] at eq
    rw [eq, loopTicks]
  | succ l ih =>
    intro j hj
    rw [loopTicks, show n-k+(l+1) = n-j by omega, ← Nat.add_assoc, ← headTicks]
    exact ih (j+1) (by omega)

theorem head_end (m : ℕ) (hk : k ≤ n) : headTicks m n k + 3 = ticks m n k := by
  simpa only [Nat.sub_self, loopTicks] using head_add_tail m (le_refl k) hk

/-- Values visible just before the test for visit i. -/
structure Head (p q : ℕ) (A : Data m n) (t : Column m) (k i : ℕ) (x : Memory) : Prop where
  table : Snapshot p q A t (GramCore.run A t i) i x
  left : x 217 = ((k-i : ℕ) : ℤ)

theorem next_head (lay : GramLayout W p q m n) (wide : AtCuts W A t)
    (hi : i < k) (hk : k ≤ n) (start : Head p q A t k i s.mem)
    (live : s.halted = false) (here : At P s.pc (code loopText s.pc)) :
    ∃ y, run P (1 + (stageTicks m (n-i)+1) + 2) s = PMF.pure y ∧
      y.pc = s.pc ∧ y.halted = false ∧ Head p q A t k (i+1) y.mem := by
  change At P s.pc (fragment ctl (.whilePos 217 (lowered body)) s.pc) at here
  obtain ⟨test, _, branch, edge⟩ := here.whileParts
  let x := testState 217 (s.pc+3) s
  have on : 0 < s.mem 217 := by rw [start.left]; omega
  have pc : x.pc = s.pc+3 := by simp [x, testState_pc, on]
  have atBody : At P x.pc (code body x.pc) := pc.symm ▸ branch
  let j : Fin n := ⟨i, hi.trans_le hk⟩
  have count : s.mem 217 = ((k-(i+1)+1 : ℕ) : ℤ) := by rw [start.left]; omega
  obtain ⟨a, path, next, left⟩ := body_exact lay wide j
    (show i+(k-(i+1)+1) ≤ n by omega) start.table count
  obtain ⟨b, mem, ret, running, spans⟩ := path.steps x rfl
  have back : At P b.pc [.const ctl 1, .jmpPos ctl s.pc] := by rw [ret, pc]; exact edge
  refine ⟨transfer ctl s.pc b, ?_, transfer_pc .., rfl, ?_⟩
  · have first : run P 1 s = PMF.pure x := test_run live test
    rw [run_add, run_add P 1, first, PMF.pure_bind, (spans P rfl atBody _ le_rfl).run,
      PMF.pure_bind]
    exact run_transfer _ _ _ _ (running rfl) back
  · rw [transfer_mem, mem]
    exact ⟨next.control lay, by simp [show ctl = 256 from rfl, Finsupp.update_apply, left]⟩

/-- The actual host run reaches each intermediate cut. In particular,
at i=k register 217 is zero and register 216 is still n-k. -/
theorem head_at (lay : GramLayout W p q m n) (input : CutInput p q A t k s.mem)
    (hk : k ≤ n) (ind : LinearIndependent ℚ (GramCore.basis A).col) (small : Small w A t)
    (wide : 3*GramActual.field m n w ≤ W.width) (live : s.halted = false)
    (here : At P s.pc (cutProgram s.pc)) (hi : i ≤ k) :
    ∃ y, run P (headTicks m n i) s = PMF.pure y ∧ y.pc = s.pc+13 ∧
      y.halted = false ∧ Head p q A t k i y.mem := by
  induction i with
  | zero =>
    obtain ⟨a, path, ready, num⟩ := init_exact lay input small (input_width wide)
    obtain ⟨y, mem, pc, running, spans⟩ := path.steps s rfl
    refine ⟨y, (spans P live here.first _ le_rfl).run, pc, running live, ?_⟩
    rw [mem]
    exact ⟨ready, num⟩
  | succ i ih =>
    obtain ⟨x, first, pc, running, start⟩ := ih (by omega)
    have atLoop : At P x.pc (code loopText x.pc) := by rw [pc]; exact here.second
    obtain ⟨y, one, same, ok, next⟩ := next_head lay (GramActual.stages ind small wide)
      hi hk start running atLoop
    refine ⟨y, ?_, same.trans pc, ok, next⟩
    rw [headTicks, run_add, first, PMF.pure_bind]
    exact one

/-- The same final state, reached by splitting at an arbitrary intermediate
snapshot. The remainder runs in place, starting with the test at PC+13. -/
theorem split_at (lay : GramLayout W p q m n) (input : CutInput p q A t k s.mem)
    (hk : k ≤ n) (ind : LinearIndependent ℚ (GramCore.basis A).col) (small : Small w A t)
    (wide : 3*GramActual.field m n w ≤ W.width) (live : s.halted = false)
    (here : At P s.pc (cutProgram s.pc)) (hi : i ≤ k)
    (law : run P (ticks m n k) s = PMF.pure z) :
    ∃ y, run P (headTicks m n i) s = PMF.pure y ∧ y.pc = s.pc+13 ∧
      y.halted = false ∧ Head p q A t k i y.mem ∧
      run P (loopTicks m (n-k) (k-i)) y = PMF.pure z := by
  obtain ⟨y, first, pc, running, state⟩ := head_at lay input hk ind small wide live here hi
  rw [← head_add_tail m hi hk, run_add, first, PMF.pure_bind] at law
  exact ⟨y, first, pc, running, state, law⟩

#print axioms headTicks
#print axioms head_add_tail
#print axioms next_head
#print axioms head_at
#print axioms split_at
end CVPRelease.CutGram
