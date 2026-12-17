import ExactCVP.ReleasePublicCopyBoundary

/-!
# End-to-end rank-zero instance

For zero columns every possible coefficient tuple is nearest. Four real
constant writes prepare the shared encoder. This proof exercises the
terminal composition starting from the unmodified public input. An arbitrary
suffix remains in the code image throughout.
-/

namespace CVPRelease.PublicCopy

open LinftySVP.Algorithm (Program State Memory run bits addressBits loadBits init WellFormed)
open LinftySVP.Algorithm.Structured (At SameOutside fragment)
open LinftySVP.Layered.Main (Text lowered Window ctl)
open RSA.RAM.Lib (rg)
open RSA.RAM.Lib.Compose (Runs)
open RSA.RAM.Lib.Build (Trace)
open RSA.Machine.Primitives

open CVPRelease.Flow
open LinftySVP.Layered.Main.Impl.Kit (Ops safeBlock safeOp evalBlock)
open LinftySVP.Layered (operands memoryAddresses block)
open LinftySVP.Layered.Main (bank)
open RSA.RAM.Lib.Compose (address_word)
open scoped ENNReal

def zeroOps : Ops :=
  [.const r[200] 1, .const r[202] 258, .const r[203] 0, .const r[204] 258]

def zeroProgram (suffix : Program) : Program :=
  OutStream.code (block zeroOps) 0 ++ writebackCode 4 ++ suffix

def zeroBudget : ℕ :=
  (window 258 1).unit 4 * 4 + writebackBound (window 258 1) 4 1

theorem setup_zero (suffix : Program) (m : Memory) :
    ∃ u : State, run (zeroProgram suffix) 4 (init m) = PMF.pure u ∧
      u.pc = 4 ∧ u.time ≤ (window 258 1).unit 4 * 4 ∧
      u.halted = false ∧ Ready (window 258 1) u.mem 258 (some (0 : Spec.Coeff 0)) ∧
      At (zeroProgram suffix) u.pc (writebackCode u.pc) := by
  let w := window 258 1
  have wc : bits (258 : ℤ) ≤ (w.env 0).width := address_word (i := 258) (by decide)
  have wz : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have safe : safeBlock w zeroOps m := by
    simp [zeroOps, safeBlock, safeOp, LinftySVP.Algorithm.Structured.Named.Op.lower,
      LinftySVP.Algorithm.Structured.Op.instruction,
      memoryAddresses, operands, wc, wz, Writer.word_one]
    decide
  have path := LinftySVP.Layered.Main.Impl.Kit.Steps.block zeroOps safe
  obtain ⟨u, mem, pc, live, span⟩ := path (init m) rfl
  have here : At (zeroProgram suffix) 0 (OutStream.code (block zeroOps) 0) :=
    (At.self (zeroProgram suffix)).left.left
  have first := span (zeroProgram suffix) rfl here 4 le_rfl
  have pos : u.pc = 4 := pc
  have time : u.time ≤ 0 + w.unit 4 * 4 := first.time
  rw [Nat.zero_add] at time
  refine ⟨u, first.run, pos, time, live rfl, ?_, ?_⟩
  · apply zero_ready
    all_goals simp [mem, evalBlock, zeroOps, LinftySVP.Algorithm.Structured.Named.Op.lower,
      LinftySVP.Algorithm.Structured.Op.eval, Finsupp.update_apply]
  · rw [pos]
    exact (At.self (zeroProgram suffix)).left.right

/-- The charged terminal interface is inhabited here without an upstream
probability hypothesis or any memory premise. -/
theorem zero_terminal {m : ℕ} (B : Spec.Basis m 0) (t : Fin m → ℚ) (suffix : Program) :
    ∃ μ ν, Charged (zeroProgram suffix) B t zeroBudget writeDuration μ ν := by
  obtain ⟨u, path, pc, time, live, ready, here⟩ := setup_zero suffix (loadBits (Spec.cvpBits B t))
  let x : Return 0 := ⟨some 0, u, 4⟩
  have start : Segment (zeroProgram suffix) (init (loadBits (Spec.cvpBits B t))) (zeroBudget+1)
      (PMF.pure x) := by
    have cut := (Flow.at_entry (zeroProgram suffix) u (some (0 : Spec.Coeff 0))).prepend path
    rw [PMF.pure_map] at cut
    have pos : 1 ≤ (window 258 1).unit 4 := by
      unfold Window.unit LinftySVP.Layered.price
      omega
    exact cut.weaken (by unfold zeroBudget; omega)
  have all : ∀ y ∈ (PMF.pure x).support, ArrayEntry (zeroProgram suffix) zeroBudget y := by
    intro y hy
    obtain rfl : y = x := (PMF.mem_support_pure_iff ..).mp hy
    refine ⟨live, here, window 258 1, 258, ready, ?_⟩
    have poly := total_poly (y := some (0 : Spec.Coeff 0)) (w := window 258 1) ready.fits 4
    change u.time + totalBudget _ u.pc _ _ _ _ ≤ _
    rw [pc]
    exact Nat.add_le_add time poly
  have good : NearestMass B t (PMF.pure x) := by
    have nearest : Spec.Nearest B t 0 := by
      intro z
      have zero : z = 0 := funext (fun i => Fin.elim0 i)
      rw [zero]
    unfold NearestMass
    rw [PMF.toOuterMeasure_pure_apply, ite_eq_left (show x ∈
      {y : Return 0 | ∃ z, y.value = some z ∧ Spec.Nearest B t z} from ⟨0, rfl, nearest⟩)]
    rw [ENNReal.div_le_iff (by norm_num) (by norm_num), one_mul]
    norm_num
  exact ⟨PMF.pure x, writeback_terminal start all good⟩

/-- An explicit absorbing run with the actual halt at PC 123. -/
theorem zero_exec (suffix : Program) (m : Memory) :
    ∃ z, run (zeroProgram suffix) 54 (init m) = PMF.pure z ∧ z.pc = 123 ∧ z.halted = true ∧
      z.mem 0 = 1 ∧ z.mem 1 = 2 ∧ Spec.Stores z.mem [true] ∧
      ∀ k ≥ 54, run (zeroProgram suffix) k (init m) = PMF.pure z := by
  obtain ⟨u, path, pc, _, live, ready, here⟩ := setup_zero suffix m
  obtain ⟨z, h⟩ := writeback_placed ready live here
  change Delivery _ _ _ _ _ _ (Spec.answer (0 : Spec.Coeff 0))
    (1 + OutStream.cost true (List.ofFn (0 : Spec.Coeff 0))) at h
  rw [Wire.answer_zero, List.ofFn_zero] at h
  have full : run (zeroProgram suffix) 54 (init m) = PMF.pure z := by
    rw [show 54 = 4+50 by decide, LinftySVP.Algorithm.run_add, path, PMF.pure_bind]
    exact h.run_eq
  refine ⟨z, full, ?_, h.stopped, h.header.1, (h.tags ⟨0, by decide⟩).1, h.stores, ?_⟩
  · rw [h.final_pc, pc]
    rfl
  · intro k hk
    conv_lhs =>
      rw [← Nat.add_sub_of_le hk, LinftySVP.Algorithm.run_add, full, PMF.pure_bind]
    exact LinftySVP.Algorithm.run_halted _ _ z h.stopped

end CVPRelease.PublicCopy

#print axioms CVPRelease.PublicCopy.zeroProgram
#print axioms CVPRelease.PublicCopy.zero_exec
#print axioms CVPRelease.PublicCopy.zero_terminal
