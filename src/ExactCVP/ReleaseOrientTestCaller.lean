import ExactCVP.ReleaseOrientTestTests
import ExactCVP.ReleaseOrientTestExact

/-! Placed boundary tests with stale scratch, an old result, a negative
count word and two caller array cells. The jump returns to PC zero on
sparse input and falls through to PC 24 on dense input. -/

namespace CVPRelease.OrientTest.Tests

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open CVP.Parameters (hot)

def callerCode : Program :=
  [.halt] ++ fragment ctl (lowered program) 1 ++ [.jmpPos 210 0, .halt]

theorem caller_placed : At callerCode 1 (fragment ctl (lowered program) 1) := by
  have pos : At callerCode 0 (([.halt] : Program) ++ fragment ctl (lowered program) 1) :=
    (At.self callerCode).left
  exact pos.right

theorem caller_jump : callerCode[23]? = some (.jmpPos 210 0) := by
  have suffix : At callerCode 23 [.jmpPos 210 0, .halt] := by
    have after : At callerCode (([.halt] : Program) ++ fragment ctl (lowered program) 1).length
        [.jmpPos 210 0, .halt] := (At.self callerCode).right
    simpa [program_size] using after
  exact suffix 0 (by decide)

noncomputable def dirty (u v : ℕ) : Memory :=
  Finsupp.single 200 10 + Finsupp.single 201 7 + Finsupp.single 202 3 +
  Finsupp.single 203 (u : ℤ) + Finsupp.single 204 (v : ℤ) + Finsupp.single 205 (-99) +
  Finsupp.single 21 (-17) + Finsupp.single 22 (2^180) + Finsupp.single 27 (-4) +
  Finsupp.single 210 90 + Finsupp.single 211 (-16) + Finsupp.single 212 777 +
  Finsupp.single 256 (-3) + Finsupp.single 257 (-19) + Finsupp.single 8192 (2^200)

theorem dirty_input (u v : ℕ) : AtInput ⟨7, 3⟩ 10 u v (dirty u v) := by
  constructor <;> simp [dirty]

theorem dirty_other (u v : ℕ) :
    dirty u v 205 = -99 ∧ dirty u v 257 = -19 ∧ dirty u v 8192 = 2^200 := by
  simp [dirty]

def Exit (s : State) (u v : ℕ) (flag : ℤ) (next : ℕ) : Prop :=
  ∃ (j : ℕ) (t : State), j = exactTicks ⟨7, 3⟩ 10 u v + 1 ∧ j ≤ 53 ∧
    run callerCode j s = PMF.pure t ∧ t.halted = false ∧
    t.pc = next ∧ t.mem 210 = flag ∧ t.mem 211 = 128 ∧ t.mem 212 = 65536 ∧
    t.mem 205 = -99 ∧ t.mem 257 = -19 ∧ t.mem 8192 = 2^200 ∧
    WritePrefix callerCode s j writes ∧ BudgetGate.AccessBelow callerCode s j 257 ∧
    t.time ≤ s.time + bitTime 10 (dataWidth ⟨7, 3⟩ u v) (addressBits s.pc) + price 8 1

private theorem caller_from {u v next : ℕ} {flag : ℤ} {s : State}
    (atPC : s.pc = 1) (running : s.halted = false)
    (i : AtInput ⟨7, 3⟩ 10 u v s.mem)
    (other : s.mem 205 = -99 ∧ s.mem 257 = -19 ∧ s.mem 8192 = 2^200)
    (word : ((decide (u * v ≤ threshold ⟨7, 3⟩ 10)).toNat : ℤ) = flag)
    (dest : (if u * v * 2 ^ hot ⟨7, 3⟩ 10 ≤ 2 ^ 10 then 0 else 24) = next) :
    Exit s u v flag next := by
  have put : At callerCode s.pc (fragment ctl (lowered program) s.pc) := by
    rw [atPC]
    exact caller_placed
  have jump : callerCode[s.pc + 22]? = some (.jmpPos 210 0) := by
    rw [atPC]
    exact caller_jump
  obtain ⟨j, z, t, ret, _, path, live, out, pc, pre, access, cost⟩ :=
    dispatch_placed i running put jump
  rw [atPC] at pc
  have steps := exact_length ⟨Nat.lt_succ_self 256, le_rfl⟩ i ret.steps
  have bound : j ≤ 52 := ret.count
  obtain ⟨old, first, last⟩ := other
  exact ⟨j + 1, t, congrArg Nat.succ steps, Nat.succ_le_succ bound, path, live,
    pc.trans dest, out.bit.trans word,
    out.power, out.limit, (out.frame 205 (by simp [writes, BudgetGate.scratch])).trans old,
    (out.above 257 (by decide)).trans first, (out.above 8192 (by decide)).trans last,
    pre, access, cost⟩

def CallerCase (u v : ℕ) (flag : ℤ) (next : ℕ) : Prop :=
  Exit ⟨1, dirty u v, false, 91, space (dirty u v)⟩ u v flag next

private theorem caller {u v next : ℕ} {flag : ℤ}
    (word : ((decide (u * v ≤ threshold ⟨7, 3⟩ 10)).toNat : ℤ) = flag)
    (dest : (if u * v * 2 ^ hot ⟨7, 3⟩ 10 ≤ 2 ^ 10 then 0 else 24) = next) :
    CallerCase u v flag next :=
  caller_from (s := ⟨1, dirty u v, false, 91, space (dirty u v)⟩)
    rfl rfl (dirty_input u v) (dirty_other u v) word dest

theorem placed_tie : CallerCase 8 16 1 0 := by
  apply caller <;> decide

theorem placed_dense : CallerCase 3 43 0 24 := by
  apply caller <;> decide

theorem placed_empty : CallerCase 0 43 1 0 := by
  apply caller <;> decide

/-- Including the caller jump, the dense path saves the two transfer steps. -/
theorem caller_ticks :
    exactTicks ⟨7, 3⟩ 10 8 16 + 1 = 53 ∧
    exactTicks ⟨7, 3⟩ 10 3 43 + 1 = 51 ∧
    exactTicks ⟨7, 3⟩ 10 0 43 + 1 = 53 := by decide

#print axioms callerCode
#print axioms caller_ticks
#print axioms placed_tie
#print axioms placed_dense
#print axioms placed_empty

end CVPRelease.OrientTest.Tests
