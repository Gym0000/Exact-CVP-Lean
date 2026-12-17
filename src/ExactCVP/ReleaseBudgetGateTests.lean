import ExactCVP.ReleaseBudgetGateAgreement

/-!
# Boundary checks

These tests specialize the actual returning execution. They quantify over
all prior contents of the scratch and output cells, as well as the caller's
other memory. The count word can be immediately above the control register.
-/

namespace CVPRelease.BudgetGate
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Parameters (Schedule hot)

namespace Tests

def request (n a b pairs : ℕ) : Request := ⟨⟨2, 100000⟩, n, a, b, pairs⟩

/-- The precondition uses a concrete address and a fixed 32-bit data budget.
The count condition vanishes when the first decision is false. -/
def Case (d : Request) (t : ℕ) (a b : ℤ) : Prop :=
  ∀ m, d.AtInput m → (d.pass = true → CountAt m 257 t) →
    Runs (localWindow d.n 32 258) gate m (10*d.n+36) writes
      (fun y => y 210 = a ∧ y 211 = b ∧ Output d t m y)

private theorem check {d : Request} {t : ℕ} {a b : ℤ} (h : d.Fits 32)
    (wt : t < 2^32)
    (first : (d.pass.toNat : ℤ) = a) (last : ((d.answer t).toNat : ℤ) = b) :
    Case d t a b := by
  intro m input count
  rw [← ticks_eq]
  have room : Room (localWindow d.n 32 258) d.n 32 := ⟨Nat.lt_succ_of_lt (by decide), le_rfl⟩
  have data : d.pass = true → Measured (localWindow d.n 32 258) 32 m 257 t :=
    fun ok => ⟨count ok, by decide, Nat.lt_succ_self _, wt⟩
  exact (gate_agreement room h input data).result (fun _ _ out =>
    ⟨out.bit.trans first, out.accepted.trans last, out⟩)

/-- Both countdowns start at zero. -/
theorem all_zero : Case (request 0 0 0 0) 0 1 1 := by
  apply check <;> first | decide | constructor <;> decide

theorem exact_fixed_zero : Case (request 0 17 23 472) 0 1 1 := by
  apply check <;> first | decide | constructor <;> decide

theorem exact_fixed_one : Case (request 0 17 23 472) 1 1 0 := by
  apply check <;> first | decide | constructor <;> decide

/-- The first failed charge can have no pointer or count at all. -/
theorem one_over_fixed {m : Memory} (i : (request 0 17 23 473).AtInput m) :
    Runs (localWindow 0 32 257) gate m 36 writes
      (fun y => y 210 = 0 ∧ y 211 = 0 ∧ y 212 = -1) := by
  have fit : (request 0 17 23 473).Fits 32 := by constructor <;> decide
  have r : Room (localWindow 0 32 257) 0 32 := ⟨by decide, le_rfl⟩
  have fail : (request 0 17 23 473).pass = false := by decide
  apply (gate_run r fit i (p := 0) (t := 0) (by simp [fail])).result
  intro y _ out
  exact ⟨out.bit, out.accepted, out.balance⟩

/-- At n = 20 the tile costs 32 and the limit is 536870912. -/
theorem exact_total : Case (request 20 8 8 16) 16777215 1 1 := by
  apply check <;> first | decide | constructor <;> decide

/-- Remainder 31 is discarded by integer division. -/
theorem last_whole : Case (request 20 1 0 0) 16777215 1 1 := by
  apply check <;> first | decide | constructor <;> decide

theorem first_excess : Case (request 20 1 0 0) 16777216 1 0 := by
  apply check <;> first | decide | constructor <;> decide

theorem max_word : Case (request 20 1 0 0) 4294967295 1 0 := by
  apply check <;> first | decide | constructor <;> decide

/-- The additions need more than the unsigned input width. -/
theorem wide_sum : Case (request 10 4294967295 4294967295 4294967295) 0 0 0 := by
  apply check <;> first | decide | constructor <;> decide

/-- Exercise the first nonzero n/q without computing a large power in the test. -/
theorem hot_edge :
    (request 99999 0 0 0).limitExp = 99999 ∧
    (request 100000 0 0 0).limitExp = 99999 ∧
    (request 100000 0 0 0).tileExp = 25000 := by decide

/-- Stale positive result bits, a large old accumulator, and a negative
count pointer. The caller enters at PC 1 with both a prefix and a suffix. -/
theorem dirty_rejection :
    let m : Memory := Finsupp.single 201 2 + Finsupp.single 202 100000 +
      Finsupp.single 205 513 + Finsupp.single 206 (-7) + Finsupp.single 22 (2^100) +
      Finsupp.single 210 1 + Finsupp.single 211 1 + Finsupp.single 256 (-4)
    let s : State := ⟨1, m, false, 19, space m⟩
    let P : Program := [.halt] ++ fragment ctl (lowered gate) 1 ++ [.halt]
    ∃ (k : ℕ) (z : State), k ≤ 21 ∧ run P k s = PMF.pure z ∧
      z.pc = 50 ∧ z.halted = false ∧ z.mem 210 = 0 ∧ z.mem 211 = 0 ∧
      z.mem 206 = -7 ∧ AtSteps P k s (fun mem op => 257 ∉ memoryAddresses mem op) := by
  intro m s P
  have i : (request 0 0 0 513).AtInput s.mem := by
    constructor <;> simp [s, m, request]
  have fit : (request 0 0 0 513).Fits 17 := by constructor <;> decide
  have r : Room (localWindow 0 17 257) 0 17 := ⟨by decide, le_rfl⟩
  have put : At P s.pc (fragment ctl (lowered gate) s.pc) := by
    have pos : At P 0 (([.halt] : Program) ++ fragment ctl (lowered gate) 1) :=
      (At.self P).left
    exact pos.right
  obtain ⟨k, z, _, le, off, no, _, _, fr, _, pc, live, path, _, _, skipped, _⟩ :=
    reject_without_read r fit i (by decide) rfl put
  have ptr : s.mem 206 = -7 := by simp [s, m]
  exact ⟨k, z, le, path, pc, live, off, no,
    (fr _ (by simp [writes, firstWrites, secondWrites, scratch])).trans ptr, skipped 257 (by decide)⟩

#print axioms dirty_rejection
#print axioms exact_fixed_zero
#print axioms exact_fixed_one
#print axioms last_whole
#print axioms first_excess
#print axioms max_word
#print axioms hot_edge
#print axioms all_zero
#print axioms one_over_fixed
#print axioms exact_total
#print axioms wide_sum

end Tests
end CVPRelease.BudgetGate
