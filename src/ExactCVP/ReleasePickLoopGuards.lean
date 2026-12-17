import ExactCVP.ReleasePickLoopPlaced

/-! # Exact arrivals at the outer loop guard in arbitrary host code -/

namespace CVPRelease.PickLoop

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open CVP.Parameters (ell)
open PickScan
open ExpLoop (Exact)

open LinftySVP.Algorithm (run_add)
variable {m n i j H : ℕ} {a : Fin m → Fraction} {d : Arrays} {p : Fraction}
  {W : Window} {u v : Memory} {xs : Fin m → ℚ} {s : ℚ}

variable {entry : State} {P : Program} {k : ℕ}

def guardClock (xs : Fin m → ℚ) (s : ℚ) (n k : ℕ) := setupSteps n + elapsed xs s n k
def callClock (xs : Fin m → ℚ) (s : ℚ) (n k : ℕ) := guardClock xs s n k + (1+3)
def returnClock (xs : Fin m → ℚ) (s : ℚ) (n k : ℕ) :=
  callClock xs s n k + callSteps xs s n (k+1)

theorem guard_zero (xs : Fin m → ℚ) (s : ℚ) (n : ℕ) :
    guardClock xs s n 0 = setupSteps n := rfl

theorem guard_next (xs : Fin m → ℚ) (s : ℚ) (n k : ℕ) :
    guardClock xs s n (k+1) = guardClock xs s n k + (1+(visitSteps xs s n k+2)) := by
  rw [guardClock, elapsed, guardClock, Nat.add_assoc]

theorem guard_final (xs : Fin m → ℚ) (s : ℚ) (n : ℕ) :
    fuel xs s n = guardClock xs s n (Pick.count n) + 3 := by
  rw [fuel, guardClock, Nat.add_assoc]

theorem guard_strict (xs : Fin m → ℚ) (s : ℚ) (n : ℕ) :
    StrictMono (guardClock xs s n) :=
  fun _ _ lt => Nat.add_lt_add_left (elapsed_strict xs s n lt) _

theorem call_strict (xs : Fin m → ℚ) (s : ℚ) (n : ℕ) :
    StrictMono (callClock xs s n) :=
  fun _ _ lt => Nat.add_lt_add_right (guard_strict xs s n lt) _

theorem clock_order (xs : Fin m → ℚ) (s : ℚ) (n : ℕ) (hk : k < Pick.count n) :
    guardClock xs s n k < callClock xs s n k ∧
    callClock xs s n k < returnClock xs s n k ∧
    returnClock xs s n k + 1 < guardClock xs s n (k+1) ∧
    guardClock xs s n (k+1) < fuel xs s n := by
  have last := (guard_strict xs s n).monotone (show k+1 ≤ Pick.count n from hk)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold callClock; omega
  · unfold returnClock callSteps pairSteps; omega
  · rw [guard_next]
    unfold returnClock callClock visitSteps
    omega
  · rw [guard_final]; omega

/-- All outer tests fetch the same jump. The index counts completed
calls and 46 counts the calls that remain. -/
theorem guard_at (l : Layout W d m (pairWidth (uniformBits a p n))) (hn : 0 < n)
    (sep : Apart d m writes) (hx : ∀ r, Represents (a r) (xs r)) (hs : Represents p s)
    (src : Source a d p n entry.mem) (live : entry.halted = false)
    (code : At P entry.pc (fragment ctl (lowered text) entry.pc)) (hk : k ≤ Pick.count n) :
    ∃ v, run P (guardClock xs s n k) entry = PMF.pure v ∧
      v.pc = entry.pc+25 ∧ v.halted = false ∧ Source a d p n v.mem ∧
      Head xs s n k (Pick.count n-k) v.mem := by
  induction k with
  | zero =>
    obtain ⟨u, path, out, fr, _⟩ := prepare_exact (xs := xs) (s := s)
      (room_of_layout l) src sep
    obtain ⟨v, mem, pc, awake, go⟩ := path entry rfl
    exact ⟨v, (go P live code.first _ le_rfl).run, pc, awake live,
      mem.symm ▸ src.frame sep fr, mem.symm ▸ out⟩
  | succ k ih =>
    obtain ⟨v, path, pc, alive, hv, head⟩ := ih (by omega)
    have on : 0 < v.mem 46 := by rw [head.ctlWords.left]; omega
    rw [show Pick.count n-k = Pick.count n-(k+1)+1 by omega] at head
    obtain ⟨w, one, out, fr, _⟩ := visit_exact l hn sep hx hs hv head
    have loopAt : At P v.pc (fragment ctl (.whilePos 46 (lowered visit)) v.pc) := by
      rw [pc]
      exact code.second
    obtain ⟨guard, _, atBody, edge⟩ := loopAt.whileParts
    let y := testState 46 (v.pc+3) v
    have atY : y.pc = v.pc+3 := by
      simp [y, LinftySVP.Algorithm.Structured.testState_pc, on]
    obtain ⟨z, mem, finish, awake, go⟩ := one y rfl
    have backAt : At P z.pc [.const ctl 1, .jmpPos ctl v.pc] := by
      rw [finish, atY]
      exact edge
    let back := transfer ctl v.pc z
    have memBack : back.mem = w.update ctl 1 := by
      rw [LinftySVP.Algorithm.Structured.transfer_mem, mem]
    have start : run P 1 v = PMF.pure y := LinftySVP.Layered.test_run alive guard
    have move : run P (visitSteps xs s n k) y = PMF.pure z :=
      (go P rfl (atY.symm ▸ atBody) _ le_rfl).run
    refine ⟨back, ?_, (LinftySVP.Algorithm.Structured.transfer_pc ..).trans pc, rfl, ?_, ?_⟩
    · rw [guard_next, run_add, path, PMF.pure_bind, run_add, start, PMF.pure_bind,
        run_add, move, PMF.pure_bind]
      exact run_transfer P _ _ _ (awake rfl) backAt
    · rw [memBack]
      exact hv.frame sep (fr.update (by decide) _)
    · rw [memBack]
      exact out.transfer

#print axioms fuel
#print axioms guard_at
#print axioms clock_order

end CVPRelease.PickLoop
