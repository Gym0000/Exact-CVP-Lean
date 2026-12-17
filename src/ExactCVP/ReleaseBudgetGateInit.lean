import ExactCVP.ReleaseBudgetGatePower

/-! The integer divisions and subtractions that initialize the two loops. -/

namespace CVPRelease.BudgetGate
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Parameters (Schedule hot)

variable {w : Window} {d : Request} {m : Memory} {B : ℕ}

theorem limit_init_run (r : Room w d.n B) (fit : d.Fits B) (i : d.AtInput m) :
    Runs w (block limitInit) m 4 scratch (PowState d.limitExp d.limitExp) := by
  have hi := r.bank
  have le : d.n / d.c.q ≤ d.n := Nat.div_le_self _ _
  have hotEq : m 200 / m 202 = ((d.n / d.c.q : ℕ) : ℤ) := by
    rw [i.n, i.q, Int.natCast_ediv]
  have wh : bits (m 200 / m 202) ≤ (w.env 0).width := by
    rw [hotEq]
    exact r.rank.mono le
  have wn : bits (m 200) ≤ (w.env 0).width := i.n ▸ r.rank
  have wq : bits (m 202) ≤ (w.env 0).width := i.q ▸ r.data fit.q
  have one : bits (1 : ℤ) ≤ (w.env 0).width := r.small (x := 1) (by decide)
  apply Runs.block
  · simp [limitInit, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, wh, wn, wq, one]
    omega
  · simp [limitInit, writesIn, Named.Op.lower, Op.writeAddress, scratch]
  · refine ⟨le_rfl, ?_, ?_, ?_⟩
    · simp [limitInit, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply]
    · simp [limitInit, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
        i.n, i.q, Request.limitExp, hot, Nat.cast_sub le, Int.natCast_ediv]
    · simp [limitInit, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply]

theorem tile_init_run (r : Room w d.n B) (fit : d.Fits B) (i : d.AtInput m) :
    Runs w (block tileInit) m 8 scratch (PowState d.tileExp d.tileExp) := by
  let b := CVP.Parameters.block d.n
  have hi := r.bank
  have le : 3*b ≤ d.n := by unfold b CVP.Parameters.block; omega
  have divle : b / d.c.h ≤ 3*b := by have := Nat.div_le_self b d.c.h; omega
  have beq : m 200 / 10 = (b : ℤ) := by
    rw [i.n]
    exact (Int.natCast_ediv d.n 10).symm
  have deq : m 200 / 10 / m 201 = ((b / d.c.h : ℕ) : ℤ) := by
    rw [beq, i.h, Int.natCast_ediv]
  have meq : 3 * (m 200 / 10) = ((3*b : ℕ) : ℤ) := by rw [beq]; simp
  have wn : bits (m 200) ≤ (w.env 0).width := i.n ▸ r.rank
  have wh : bits (m 201) ≤ (w.env 0).width := i.h ▸ r.data fit.h
  have wb : bits (m 200 / 10) ≤ (w.env 0).width := by
    rw [beq]
    exact r.rank.mono (by omega)
  have wd : bits (m 200 / 10 / m 201) ≤ (w.env 0).width := by
    rw [deq]
    exact r.rank.mono (divle.trans le)
  have wt : bits (3 * (m 200 / 10)) ≤ (w.env 0).width := by
    rw [meq]
    exact r.rank.mono le
  have one : bits (1 : ℤ) ≤ (w.env 0).width := r.small (x := 1) (by decide)
  have three : bits (3 : ℤ) ≤ (w.env 0).width := r.small (x := 3) (by decide)
  have ten : bits (10 : ℤ) ≤ (w.env 0).width := r.small (x := 10) (by decide)
  apply Runs.block
  · simp [tileInit, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, wn, wh, wb, wd, wt, one, three, ten]
    omega
  · simp [tileInit, writesIn, Named.Op.lower, Op.writeAddress, scratch]
  · refine ⟨le_rfl, ?_, ?_, ?_⟩
    · simp [tileInit, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply]
    · simp [tileInit, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply]
      rw [meq, deq]
      exact (Nat.cast_sub divle).symm
    · simp [tileInit, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply]

end CVPRelease.BudgetGate
