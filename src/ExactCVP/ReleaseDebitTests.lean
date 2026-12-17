import ExactCVP.ReleaseDebitCost

/-! # Boundary cases of the physical code -/

namespace CVPRelease.Debit

open CVP.BlockSearch BudgetGate
open CVP.Parameters (Schedule)
open TileCount (Rows volume side countBits)
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace Tests

def sched : Schedule := ⟨2, 100000⟩

/-- Check the three rounded words as well as the price and both effects.
All noninput memory, including old credit flags and control, is arbitrary. -/
def Case (c : Schedule) (n v : ℕ) (row : ℕ × ℕ) (Q : ℕ)
    (ra rb rv price left flag : ℤ) : Prop :=
  ∀ m, Input c n v row Q m →
    Runs (window c n v row Q) program m (fuel n) footprint (fun u =>
      u 27 = ra ∧ u 28 = rb ∧ u 29 = rv ∧ u 137 = price ∧ u 135 = left ∧
      u 136 = flag ∧ u 22 = m 22 ∧ u 235 = m 235)

private theorem check {c : Schedule} {n v Q : ℕ} {row : ℕ × ℕ}
    {ra rb rv price left flag : ℤ}
    (a : (blocks row.1 (side n) : ℤ) = ra)
    (b : (blocks row.2 (side n) : ℤ) = rb)
    (depth : (blocks v (side n) : ℤ) = rv)
    (cost : (charge c n v row : ℤ) = price)
    (credit : (remaining Q (charge c n v row) : ℤ) = left)
    (decision : (if charge c n v row ≤ Q then (1 : ℤ) else 0) = flag) :
    Case c n v row Q ra rb rv price left flag := by
  intro m i
  exact (run_any_size i).result fun _ fr h =>
    ⟨h.mid.trans a, h.diff.trans b, h.depth.trans depth, h.cost.trans cost,
     h.credit.trans credit, h.flag.trans decision, fr _ (by decide), fr _ (by decide)⟩

theorem empty_mid : Case sched 20 5 (0,7) 0 0 2 2 0 0 1 := by apply check <;> decide
theorem empty_diff : Case sched 20 5 (7,0) 9 2 0 2 0 9 1 := by apply check <;> decide

/-- Large first product, then multiplication by zero. -/
theorem empty_depth : Case sched 0 0 (65537,65539) 0 65537 65539 0 0 0 1 := by
  apply check <;> decide

theorem zero_exponents : Case sched 0 1 (1,1) 1 1 1 1 1 0 1 := by apply check <;> decide

/-- T = 4, tile = 32. These axes straddle the side from below to above. -/
theorem exact : Case sched 20 5 (3,4) 64 1 1 2 64 0 1 := by apply check <;> decide
theorem short_one : Case sched 20 5 (3,4) 63 1 1 2 64 63 0 := by apply check <;> decide
theorem zero_overrun : Case sched 20 4 (4,4) 0 1 1 1 32 0 0 := by apply check <;> decide
theorem clipped : Case sched 20 8 (5,9) 400 2 3 2 384 16 1 := by apply check <;> decide
theorem unit_h : Case ⟨1, 0⟩ 20 4 (4,4) 16 1 1 1 16 0 1 := by apply check <;> decide

/-- The same actual placement can start with a nonzero clock, arbitrary
large stale scratch, and protected metadata and heap sentinels. -/
theorem dirty_placement :
    let m := (Finsupp.single 132 20 + Finsupp.single 133 2 + Finsupp.single 134 5 +
      Finsupp.single 135 63 + Finsupp.single 136 1 + Finsupp.single 137 (-2^200) +
      Finsupp.single 235 3 + Finsupp.single 22 4 + Finsupp.single 23 (2^250) +
      Finsupp.single 256 (-7) + Finsupp.single 217 99 + Finsupp.single 221 37 +
      Finsupp.single 212 (-12) + Finsupp.single 238 123 + Finsupp.single 513 456 : Memory)
    let s : State := ⟨1, m, false, 31, space m⟩
    let P : Program := [.halt] ++ fragment ctl (lowered program) 1 ++ [.halt]
    ∃ (k : ℕ) (z : State), k ≤ 73 ∧ run P k s = PMF.pure z ∧
      z.pc = 43 ∧ z.halted = false ∧ Preserved P s k ∧ AccessBelow P s k 257 ∧
      z.mem 135 = 63 ∧ z.mem 136 = 0 ∧ z.mem 137 = 64 ∧ z.mem 22 = 4 ∧
      z.mem 235 = 3 ∧ z.mem 217 = 99 ∧ z.mem 221 = 37 ∧ z.mem 212 = -12 ∧
      z.mem 238 = 123 ∧ z.mem 513 = 456 ∧ z.time ≤ 31 + timeBound 20 6 1 := by
  intro m s P
  have input : Input sched 20 5 (3,4) 63 s.mem := by constructor <;> simp [s, m, sched]
  have atCode : At P s.pc (fragment ctl (lowered program) s.pc) := by
    have before : At P 0 (([.halt] : Program) ++ fragment ctl (lowered program) 1) :=
      (At.self P).left
    exact before.right
  obtain ⟨k, z, h, pc, running, pure, _, _, keep, seen, time⟩ :=
    program_placed input rfl atCode
  obtain ⟨no, same, _⟩ := h.result.rejected (by decide)
  rw [show width sched 5 (3,4) 63 = 6 by decide, show addressBits s.pc = 1 by decide] at time
  have keepAt (a : ℕ) (ha : a ∉ footprint) : z.mem a = m a := h.frame a ha
  refine ⟨k, z, h.ticks, pure, pc, running, keep, seen, same, no,
    h.result.cost.trans (by decide),
    (keepAt 22 (by rw [mem_footprint]; omega)).trans ?_,
    (keepAt 235 (by rw [mem_footprint]; omega)).trans ?_,
    (keepAt 217 (by rw [mem_footprint]; omega)).trans ?_,
    (keepAt 221 (by rw [mem_footprint]; omega)).trans ?_,
    (keepAt 212 (by rw [mem_footprint]; omega)).trans ?_,
    (keepAt 238 (by rw [mem_footprint]; omega)).trans ?_,
    (keepAt 513 (by rw [mem_footprint]; omega)).trans ?_, time⟩ <;> simp [m]

#print axioms empty_mid
#print axioms empty_diff
#print axioms empty_depth
#print axioms zero_exponents
#print axioms exact
#print axioms short_one
#print axioms zero_overrun
#print axioms clipped
#print axioms unit_h
#print axioms dirty_placement

end Tests

end CVPRelease.Debit
