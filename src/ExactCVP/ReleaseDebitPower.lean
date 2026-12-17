import ExactCVP.ReleaseDebitText

/-! # Two physical powers with a preserved difference count -/

namespace CVPRelease.Debit

open CVP.BlockSearch BudgetGate
open CVP.Parameters (Schedule)
open TileCount (Rows volume side countBits)
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

variable {w : Window} {c : Schedule} {n v Q B : ℕ} {row : ℕ × ℕ} {m u : Memory}
variable {e j : ℕ}

structure Countdown (e j : ℕ) (m : Memory) : Prop where
  le : j ≤ e
  unit : m 23 = 1
  todo : m 20 = (j : ℤ)
  value : m 21 = ((2^(e-j) : ℕ) : ℤ)

theorem step_run (r : Room w n B) (he : e ≤ n) (h : Countdown e (j+1) m) :
    Runs w (block stepOps) m 2 loopCells (Countdown e j) := by
  have hi := r.bank
  have le := h.le
  have wt : bits (m 20) ≤ (w.env 0).width := h.todo ▸ r.rank.mono (le.trans he)
  have wa : bits (m 21) ≤ (w.env 0).width := by
    rw [h.value]
    exact r.pow (by omega)
  have wo : bits (m 23) ≤ (w.env 0).width := h.unit ▸ r.small (x := 1) (by decide)
  apply Runs.block
  · simp [stepOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, wa, wt, wo]
    omega
  · simp [stepOps, writesIn, Named.Op.lower, Op.writeAddress, loopCells]
  · have inc : e-j = e-(j+1)+1 := by omega
    refine ⟨by omega, ?_, ?_, ?_⟩ <;>
      simp [stepOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
        h.unit, h.todo, h.value, inc, pow_succ, mul_two]

/-- The exit test and both control transfers are included even for exponent zero. -/
theorem power_run (r : Room w n B) (he : e ≤ n) (h : Countdown e e m) :
    Runs w power m (e*5+3) loopCells (fun z => z 21 = ((2^e : ℕ) : ℤ)) := by
  apply Runs.whilePos (I := Countdown e) (n := e) (ticks := 2) r.bank (by decide) h
  · intro j s state
    change (0 < s 20 ↔ j ≠ 0) ∧ bits (s 20) ≤ _
    rw [state.todo]
    exact ⟨by omega, r.rank.mono (state.le.trans he)⟩
  · intro j s state
    apply (step_run r he state).result
    intro z _ next
    refine ⟨next.le, ?_, ?_, ?_⟩ <;>
      simp [show ctl = 256 from rfl, Finsupp.update_apply, next.unit, next.todo, next.value]
  · intro s state
    simp [Finsupp.update_apply, show ctl = 256 from rfl, state.value]

/-- Division by ten gives the block exponent. The signed subtraction agrees
with natural subtraction because the quotient is at most the block exponent. -/
theorem initial_run (r : Room w n (countBits B)) (fit : Fits c v row Q B)
    (i : Input c n v row Q m) :
    Runs w (block initialOps) m 8 scaleCells (fun z =>
      Countdown (n/10) (n/10) z ∧ z 24 = (exponent c n : ℤ)) := by
  have hi := r.bank
  have triple : 3 * (n/10) ≤ n := by omega
  have divle : n/10/c.h ≤ 3 * (n/10) := by have := Nat.div_le_self (n/10) c.h; omega
  have eq : m 132 / 10 = ((n/10 : ℕ) : ℤ) := by
    rw [i.rank]
    exact (Int.natCast_ediv n 10).symm
  have div : m 132 / 10 / m 133 = ((n/10/c.h : ℕ) : ℤ) := by
    rw [eq, i.divisor, Int.natCast_ediv (n/10) c.h]
  have mul : 3 * (m 132 / 10) = ((3*(n/10) : ℕ) : ℤ) := by rw [eq]; simp
  have wn : bits (m 132) ≤ (w.env 0).width := i.rank ▸ r.rank
  have wh : bits (m 133) ≤ (w.env 0).width :=
    i.divisor ▸ r.data (TileCount.extend_field fit.divisor)
  have wb : bits (m 132 / 10) ≤ (w.env 0).width := eq ▸ r.rank.mono (Nat.div_le_self n 10)
  have wd : bits (m 132 / 10 / m 133) ≤ (w.env 0).width := div ▸ r.rank.mono (divle.trans triple)
  have wm : bits (3 * (m 132 / 10)) ≤ (w.env 0).width := mul ▸ r.rank.mono triple
  have one : bits (1 : ℤ) ≤ (w.env 0).width := r.small (x := 1) (by decide)
  have three : bits (3 : ℤ) ≤ (w.env 0).width := r.small (x := 3) (by decide)
  have ten : bits (10 : ℤ) ≤ (w.env 0).width := r.small (x := 10) (by decide)
  apply Runs.block
  · simp [initialOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, wn, wh, wb, wd, wm, one, three, ten]
    omega
  · simp [initialOps, writesIn, Named.Op.lower, Op.writeAddress, scaleCells]
  · refine ⟨⟨le_rfl, ?_, ?_, ?_⟩, ?_⟩ <;>
      simp [initialOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply]
    · exact eq
    · rw [mul, div]
      exact (Nat.cast_sub divle).symm

structure SideReady (n : ℕ) (m : Memory) : Prop where
  length : m 25 = (side n : ℤ)
  bias : m 26 = ((side n - 1 : ℕ) : ℤ)

structure Scaled (c : Schedule) (n : ℕ) (m : Memory) : Prop extends SideReady n m where
  tile : m 21 = (Meter.tile c n : ℤ)

theorem swap_run (r : Room w n (countBits B)) (pow : m 21 = (side n : ℤ))
    (unit : m 23 = 1) (saved : m 24 = (exponent c n : ℤ)) :
    Runs w (block swapOps) m 4 scaleCells (fun z =>
      Countdown (exponent c n) (exponent c n) z ∧ SideReady n z) := by
  have hi := r.bank
  have wt : bits (m 21) ≤ (w.env 0).width := pow ▸ TileCount.side_word r
  have wo : bits (m 23) ≤ (w.env 0).width := unit ▸ r.small (x := 1) (by decide)
  have we : bits (m 24) ≤ (w.env 0).width := saved ▸ r.rank.mono (exponent_le c n)
  have one : bits (1 : ℤ) ≤ (w.env 0).width := r.small (x := 1) (by decide)
  apply Runs.block
  · simp [swapOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, wt, wo, we, one]
    omega
  · simp [swapOps, writesIn, Named.Op.lower, Op.writeAddress, scaleCells]
  · refine ⟨⟨le_rfl, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      simp [swapOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
        pow, unit, saved, Nat.cast_sub (TileCount.side_pos n)]

theorem scales_run (r : Room w n (countBits B)) (fit : Fits c v row Q B)
    (i : Input c n v row Q m) :
    Runs w scales m (scaleTicks c n) scaleCells (Scaled c n) := by
  have sub : loopCells ⊆ scaleCells := by
    simp [loopCells, scaleCells, Finset.insert_subset_iff]
  apply (initial_run r fit i).seq_same
  rintro a _ ⟨start, saved⟩
  have sideRun := (power_run r (Nat.div_le_self n 10) start).mono sub le_rfl
    (next := fun b => b 21 = (side n : ℤ) ∧ b 23 = 1 ∧ b 24 = (exponent c n : ℤ))
    (fun _ fr h => ⟨h, (fr _ (by decide)).trans start.unit, (fr _ (by decide)).trans saved⟩)
  apply sideRun.seq_same
  rintro b _ ⟨pow, unit, exp⟩
  apply (swap_run r pow unit exp).seq_same
  rintro x _ ⟨ready, sideState⟩
  apply (power_run r (exponent_le c n) ready).mono sub le_rfl
  intro y fr price
  exact ⟨⟨(fr _ (by decide)).trans sideState.length,
    (fr _ (by decide)).trans sideState.bias⟩, price⟩

#print axioms power
#print axioms power_run
#print axioms scales_run

end CVPRelease.Debit
