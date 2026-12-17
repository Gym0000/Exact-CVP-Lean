import ExactCVP.ReleaseRectSetupCode

/-! # Exact countdown from the quotient in register 20 -/
namespace CVPRelease.RectSetup

open LinftySVP.Algorithm (Memory State Program run bits addressBits WellFormed)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun)
open CVP.Parameters renaming block → exponent

open LinftySVP.Algorithm.Structured.Op renaming instruction → instr, eval → evalOp,
  writeAddress → writeAddr

variable {p : Bank} {n a b c d q : ℕ} {m u : Memory} {W : Window}

theorem div_exact (high : 265 ≤ W.hi) (bound : n ≤ W.hi) (rank : m 120 = (n : ℤ)) :
    ∃ u, ExactRun W (block divOps) m u 2 Setup.loopWrites ∧
      u 20 = (exponent n : ℤ) := by
  have wn : addressBits n ≤ (W.env 0).width := address_word bound
  have wt : bits 10 ≤ (W.env 0).width := address_word (i := 10) (by omega)
  have safe : safeBlock W divOps m := by
    simp [divOps, safeBlock, safeOp, Named.Op.lower, instr, evalOp, operands,
      memoryAddresses, Finsupp.update_apply, rank, wn, wt]
    omega
  have wr : writesIn Setup.loopWrites divOps m := by
    simp [divOps, writesIn, Named.Op.lower, writeAddr, Setup.loopWrites]
  refine ⟨_, ExactRun.ofBlock _ safe wr, ?_⟩
  simp [divOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, rank,
    CVP.Parameters.block]

/-- Invariant at the guard with j doublings still pending. -/
def Power (e j : ℕ) (s : Memory) : Prop :=
  s 20 = (j : ℤ) ∧ s 21 = ((2 ^ (e-j) : ℕ) : ℤ)

theorem double_exact {j e : ℕ} (high : 265 ≤ W.hi) (bound : e ≤ W.hi)
    (wide : e+1 ≤ (W.env 0).width) (lt : j < e) (init : Power e (j+1) m) :
    ∃ u, ExactRun W (block Setup.doubleOps) m u 3 Setup.loopWrites ∧ Power e j u := by
  have w1 : bits 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have wj : bits ((j : ℤ) + 1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word (by omega)
  have wa : addressBits (2 ^ (e-(j+1))) ≤ (W.env 0).width := by
    change (2 ^ (e-(j+1)) : ℕ).size ≤ _
    rw [Nat.size_pow]
    omega
  have safe : safeBlock W Setup.doubleOps m := by
    simp [Setup.doubleOps, safeBlock, safeOp, Named.Op.lower, instr, evalOp,
      operands, memoryAddresses, Finsupp.update_apply, init.1, init.2, wj, w1]
    repeat' apply And.intro
    all_goals first | exact (show bits (2 ^ (e-(j+1)) : ℤ) ≤ _ by simpa using
      (show bits ((2 ^ (e-(j+1)) : ℕ) : ℤ) ≤ (W.env 0).width from wa)) | omega
  have wr : writesIn Setup.loopWrites Setup.doubleOps m := by
    simp [Setup.doubleOps, writesIn, Named.Op.lower, writeAddr, Setup.loopWrites]
  refine ⟨_, ExactRun.ofBlock _ safe wr, ?_⟩
  unfold Power
  rw [show e-j = e-(j+1)+1 by omega, pow_succ]
  simp [Setup.doubleOps, evalBlock, Named.Op.lower, evalOp,
    Finsupp.update_apply, init.1, init.2, mul_two]

theorem power_exact {e : ℕ} (high : 265 ≤ W.hi) (bound : e ≤ W.hi)
    (wide : e+1 ≤ (W.env 0).width) (count : m 20 = (e : ℤ)) :
    ∃ u, ExactRun W Setup.powText m u (1+(e*6+3)) Setup.loopWrites ∧
      u 21 = ((2 ^ e : ℕ) : ℤ) := by
  let op : Named.Op (Fin 256) := .const r[21] 1
  let z := (op.lower bank 0).eval m false
  have w1 : bits 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeOp W m (op.lower bank 0) := by
    simp [op, safeOp, Named.Op.lower, instr, operands, memoryAddresses, w1]
    omega
  have wr : (op.lower bank 0).writeAddress m ∈ Setup.loopWrites := by
    simp [op, Named.Op.lower, writeAddr, Setup.loopWrites]
  have first : ExactRun W (.atom op) m z 1 Setup.loopWrites :=
    ⟨Steps.atom op (by simp [op, Named.Op.lower]) safe,
      fun i hi => (op.lower bank 0).eval_preserves m false i (fun eq => hi (eq ▸ wr)),
      prefixIn_atom op wr⟩
  have init : Power e e z := by
    simp [Power, z, op, Named.Op.lower, evalOp, Finsupp.update_apply, count]
  obtain ⟨u, loop, done, _⟩ := ExactRun.countdown (I := Power e) (r := r[20])
    (show 256 < W.hi by omega) (E := Setup.loopWrites) (by decide) bound
    (fun _ _ h => h.1)
    (by intros j s h; simpa [Power, Finsupp.update_apply, show ctl = 256 from rfl] using h)
    (fun _ _ lt h => double_exact high bound wide lt h) init
  exact ⟨u, first.seq loop, by simpa using done.2⟩

/-- No exponential bound on the address space is required. -/
theorem side_exact (high : 265 ≤ W.hi) (bound : n ≤ W.hi)
    (wide : n+1 ≤ (W.env 0).width) (rank : m 120 = (n : ℤ)) :
    ∃ u, ExactRun W sideText m u (2+(1+(exponent n*6+3))) Setup.loopWrites ∧
      u 21 = ((2 ^ exponent n : ℕ) : ℤ) := by
  have le : exponent n ≤ n := Nat.div_le_self ..
  obtain ⟨s, first, count⟩ := div_exact high bound rank
  obtain ⟨u, next, result⟩ := power_exact high (le.trans bound) (by omega) count
  exact ⟨u, first.seq next, result⟩

#print axioms side_exact

end CVPRelease.RectSetup
