import ExactCVP.ReleaseExportBody

/-!
# The descending returning copy loop

The shrinking write footprint protects each word already copied. The
bank trace lists the actual source addresses, in strictly decreasing order.
-/

namespace CVPRelease.Export

open Guest
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

variable {F out n cap pc : ℕ} {g : Memory} {xs : List ℕ} {P : Program} {s : State}

/-- Raw words, without a well-formedness or even a nonzero requirement. -/
def Payload (out n : ℕ) (g m : Memory) : Prop :=
  ∀ i < n, m (out+1+i) = g (1+i)

def sources (F : ℕ) : ℕ → List ℕ
  | 0 => []
  | j+1 => data F (j+1) :: sources F j

def roundCost (F out pc j : ℕ) (v : ℤ) : ℕ :=
  9 + addressBits (pc+12) + addressBits (j+1) + bodyCost F out j v +
    (9 + addressBits (pc+10) + 1)

def exitCost (pc : ℕ) : ℕ :=
  9 + addressBits (pc+12) + 0 + (9 + addressBits (pc+20) + 1)

def loopCost (F out pc n : ℕ) (g : Memory) : ℕ :=
  exitCost pc + ∑ j ∈ Finset.range n, roundCost F out pc j (g (j+1))

def loopSteps (n : ℕ) : ℕ := 8*n + 2

theorem body_sub (out n : ℕ) : bodyWrites out n ⊆ loopWrites out (n+1) := by
  intro a ha
  rw [mem_loopWrites]
  simp only [bodyWrites, work, Finset.mem_insert, Finset.mem_singleton] at ha
  omega

theorem loop_sub (out n : ℕ) : loopWrites out n ⊆ writes out n :=
  fun _ ha => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha)

theorem run_exit (pl : Layout P pc) (live : s.halted = false) (start : s.pc = pc+10)
    (h : Input F out cap g xs s.mem) (count : s.mem 223 = 0) :
    ∃ t, Trip F P s t 2 (exitCost pc) (loopWrites out 0) [] ∧ t.pc = pc+20 := by
  have base := h.base
  let v := testState 223 (pc+12) s
  have a : Trip F P s v 1 (9 + addressBits (pc+12) + 0) (loopWrites out 0) [] :=
    jump (by omega) live (by rw [start]; exact pl.test) count
  have vp : v.pc = pc+11 := by simp [v, testState_pc, count, start]
  have one : v.mem 222 = 1 := h.regs.2.2
  have b : Trip F P v (testState 222 (pc+20) v) 1 (9 + addressBits (pc+20) + 1)
      (loopWrites out 0) [] :=
    jump (by omega) a.live (by rw [vp]; exact pl.exit) one
  exact ⟨_, a.join b, by simp [testState_pc, one]⟩

theorem run_round (pl : Layout P pc) (live : s.halted = false) (start : s.pc = pc+10)
    (h : Input F out cap g xs s.mem) (count : s.mem 223 = ↑(n+1 : ℕ)) (le : n+1 ≤ cap) :
    ∃ t, Trip F P s t 8 (roundCost F out pc n (g (n+1))) (bodyWrites out n)
      [data F (n+1)] ∧ t.pc = pc+10 ∧ t.mem 223 = ↑n ∧ t.mem (out+(n+1)) = g (n+1) := by
  have base := h.base
  let v := testState 223 (pc+12) s
  have a : Trip F P s v 1 (9 + addressBits (pc+12) + addressBits (n+1))
      (bodyWrites out n) [] := jump (by omega) live (by rw [start]; exact pl.test) count
  have vp : v.pc = pc+12 := by
    rw [show v = testState 223 (pc+12) s from rfl, testState_pc, count, ite_eq_left (by omega)]
  obtain ⟨y, body, yp, left, copied⟩ := run_body pl a.live vp h count le
  have one : y.mem 222 = 1 := by
    have low := h.low
    exact (body.frame 222 (by simp [bodyWrites, work]; omega)).trans h.regs.2.2
  have b : Trip F P y (testState 222 (pc+10) y) 1 (9 + addressBits (pc+10) + 1)
      (bodyWrites out n) [] :=
    jump (by omega) body.live (by rw [yp]; exact pl.back) one
  exact ⟨_, (a.join body).join b, by simp [testState_pc, one], left, copied⟩

/-- This theorem has no journal-length premise. The header establishes that
separate bound before handing control to the copy loop. -/
theorem run_loop (pl : Layout P pc) (live : s.halted = false) (start : s.pc = pc+10)
    (h : Input F out cap g xs s.mem) (count : s.mem 223 = ↑n) (le : n ≤ cap) :
    ∃ t, Trip F P s t (loopSteps n) (loopCost F out pc n g) (loopWrites out n)
      (sources F n) ∧ t.pc = pc+20 ∧ Payload out n g t.mem := by
  induction n generalizing s with
  | zero =>
    obtain ⟨t, path, stop⟩ := run_exit pl live start h count
    exact ⟨t, by simpa [loopSteps, loopCost, sources] using path, stop, by intro i hi; omega⟩
  | succ n ih =>
    obtain ⟨v, first, back, next, copied⟩ := run_round pl live start h count le
    have input := h.preserve le ((first.enlarge ((body_sub out n).trans (loop_sub ..))).frame)
    obtain ⟨t, tail, stop, payload⟩ := ih first.live back input next (by omega)
    refine ⟨t, ?_, stop, ?_⟩
    · have sub : loopWrites out n ⊆ loopWrites out (n+1) := by
        intro a ha
        rw [mem_loopWrites] at ha ⊢
        omega
      rw [show loopSteps (n+1) = 8 + loopSteps n by unfold loopSteps; omega,
        show loopCost F out pc (n+1) g =
            roundCost F out pc n (g (n+1)) + loopCost F out pc n g by
          rw [loopCost, loopCost, Finset.sum_range_succ]; omega, sources]
      exact (first.enlarge (body_sub out n)).join (tail.enlarge sub)
    · intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
      · exact payload i lt
      · have low := h.low
        rw [Nat.add_assoc, Nat.add_comm 1, tail.frame _ (by rw [mem_loopWrites]; omega)]
        exact copied

end CVPRelease.Export
