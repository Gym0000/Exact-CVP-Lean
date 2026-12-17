import ExactCVP.ReleaseOrientTestPlaced

/-!
# Handoff at the first instruction after the test

A caller may branch directly on register 210. We also charge that optional
instruction here. No code at either destination is executed by this theorem.
-/

namespace CVPRelease.OrientTest

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open CVP.Parameters (Schedule hot)

variable {c : Schedule} {n u v k target : ℕ} {m y : Memory} {P : Program} {s z : State}

theorem Output.zero_one (out : Output c n u v m y) : y 210 = 0 ∨ y 210 = 1 := by
  rw [out.bit]
  cases decide (u * v ≤ threshold c n) <;> decide

theorem Output.positive (out : Output c n u v m y) :
    0 < y 210 ↔ u * v * 2 ^ hot c n ≤ 2 ^ n := by
  rw [← out.sparse]
  have := out.zero_one
  omega

/-- The original five words also serve as the front of a BudgetGate request.
The extra count word is preserved whenever it was present. -/
theorem of_budget {d : BudgetGate.Request} (qpos : 0 < d.c.q) (i : d.AtInput m) :
    AtInput d.c d.n d.u d.v m :=
  ⟨qpos, i.n, i.h, i.q, i.u, i.v⟩

theorem Output.budget {d : BudgetGate.Request} (out : Output d.c d.n d.u d.v m y)
    (i : d.AtInput m) : d.AtInput y :=
  ⟨out.rank, out.h, out.q, out.left, out.right,
    (out.frame 205 (by simp [writes, BudgetGate.scratch])).trans i.pairs⟩

private theorem jump_price (out : Output c n u v m y) (a : ℕ) :
    instructionCost y (.jmpPos 210 a) ≤ price (addressBits a + 8) 1 := by
  have bit : bits (y 210) ≤ 1 := by
    rcases out.zero_one with h | h <;> rw [h] <;> decide
  have reg : 210 < 2 ^ (addressBits a + 8) :=
    Nat.size_le.mp (show Nat.size 210 ≤ addressBits a + 8 from
      (show Nat.size 210 ≤ 8 by decide).trans (Nat.le_add_left ..))
  have dest : a < 2 ^ (addressBits a + 8) :=
    Nat.size_le.mp (Nat.le_add_right (addressBits a) 8)
  apply cost_le_price
  simp [FitsPrice, pricedAddresses, operands, reg, dest, bit]

/-- The paid return followed by the caller's jump. A taken jump goes to
the supplied sparse entry. The dense entry is the next sequential PC. -/
theorem Returned.dispatch (ret : Returned c n u v P s z k)
    (jump : P[s.pc + 22]? = some (.jmpPos 210 target)) :
    ∃ t : State,
      LinftySVP.Algorithm.run P (k + 1) s = PMF.pure t ∧ t.halted = false ∧
      t.mem = z.mem ∧
      t.pc = (if u * v * 2 ^ hot c n ≤ 2 ^ n then target else s.pc + 23) ∧
      WritePrefix P s (k + 1) writes ∧ BudgetGate.AccessBelow P s (k + 1) 257 ∧
      t.time = z.time + instructionCost z.mem (.jmpPos 210 target) ∧
      t.time ≤ s.time + bitTime n (dataWidth c u v) (addressBits s.pc) +
        price (addressBits target + 8) 1 := by
  have fetch : P[z.pc]? = some (.jmpPos 210 target) := ret.pc.symm ▸ jump
  have one := test_run ret.live fetch
  have pre : WritePrefix P z 1 writes := by
    intro j hj x hx _ op get a ha
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    obtain rfl : x = z := (PMF.mem_support_pure_iff _ _).mp hx
    obtain rfl := Option.some.inj (get.symm.trans fetch)
    cases ha
  refine ⟨testState 210 target z, ?_, rfl, rfl, ?_,
    writePrefix_append ret.run ret.written pre, ?_, rfl, ?_⟩
  · rw [run_add, ret.run, PMF.pure_bind, one]
  · simp only [testState_pc, ret.pc, ret.output.positive]
  · intro j hj x hx live op get
    by_cases early : j < k
    · exact ret.access j early x hx live op get
    · obtain rfl : j = k := by omega
      rw [ret.run] at hx
      obtain rfl : x = z := (PMF.mem_support_pure_iff _ _).mp hx
      obtain rfl := Option.some.inj (get.symm.trans fetch)
      simp [memoryAddresses]
  · exact Nat.add_le_add ret.time (jump_price ret.output target)

/-- A complete two-way physical handoff using only the five input words.
The successor PCs need no data layout and neither successor is run. -/
theorem dispatch_placed (i : AtInput c n u v s.mem) (live : s.halted = false)
    (placed : At P s.pc (fragment ctl (lowered program) s.pc))
    (jump : P[s.pc + 22]? = some (.jmpPos 210 target)) :
    ∃ (j : ℕ) (z t : State), Returned c n u v P s z j ∧
      j + 1 ≤ 5 * n + 18 ∧ run P (j + 1) s = PMF.pure t ∧ t.halted = false ∧
      Output c n u v s.mem t.mem ∧
      t.pc = (if u * v * 2 ^ hot c n ≤ 2 ^ n then target else s.pc + 23) ∧
      WritePrefix P s (j + 1) writes ∧ BudgetGate.AccessBelow P s (j + 1) 257 ∧
      t.time ≤ s.time + bitTime n (dataWidth c u v) (addressBits s.pc) +
        price (addressBits target + 8) 1 := by
  obtain ⟨j, z, ret⟩ := program_placed i live placed
  obtain ⟨t, path, running, same, pc, pre, access, _, time⟩ := ret.dispatch jump
  exact ⟨j, z, t, ret, Nat.succ_le_succ (ret.count.trans (ticks_le c n)), path,
    running, same.symm ▸ ret.output, pc, pre, access, time⟩

#print axioms Output.positive
#print axioms Output.budget
#print axioms Returned.dispatch
#print axioms dispatch_placed

end CVPRelease.OrientTest
