import ExactCVP.ReleaseDebitPrice

/-! # The signed comparison and the whole returning group debit -/

namespace CVPRelease.Debit

open CVP.BlockSearch BudgetGate
open CVP.Parameters (Schedule)
open TileCount (Rows volume side countBits)
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

variable {w : Window} {c : Schedule} {n v Q B : ℕ} {row : ℕ × ℕ} {m u : Memory}

/-- Cell 137 always contains the attempted charge, even on failure. -/
structure Result (c : Schedule) (n v : ℕ) (row : ℕ × ℕ) (Q : ℕ) (m : Memory) : Prop
    extends Priced c n v row Q m where
  credit : m 135 = (remaining Q (charge c n v row) : ℤ)
  flag : m 136 = if charge c n v row ≤ Q then 1 else 0

theorem Result.paid (h : Result c n v row Q u) (ok : charge c n v row ≤ Q) :
    u 136 = 1 ∧ u 135 = ((Q - charge c n v row : ℕ) : ℤ) ∧ u 135 + u 137 = (Q : ℤ) := by
  rw [h.flag, h.credit, remaining, ite_eq_left ok, ite_eq_left ok, h.cost]
  omega

theorem Result.rejected (h : Result c n v row Q u) (fail : Q < charge c n v row) :
    u 136 = 0 ∧ u 135 = (Q : ℤ) ∧ u 135 < u 137 := by
  rw [h.flag, h.credit, remaining, ite_eq_right fail.not_ge, ite_eq_right fail.not_ge, h.cost]
  omega

theorem Result.exact (h : Result c n v row Q u) :
    (u 136 = 1 ↔ charge c n v row ≤ Q) ∧ (u 136 = 0 ↔ Q < charge c n v row) := by
  rw [h.flag]
  split <;> omega

/-- The nonpositive arm includes equality. Its two data instructions are
followed by the compiler's transfer using control cell 256. -/
theorem settle_run (r : Room w n (countBits B)) (fit : Fits c v row Q B)
    (q : m 135 = (Q : ℤ)) (h : Priced c n v row Q m) :
    Runs w settle m 5 outputCells (Result c n v row Q) := by
  have hi := r.bank
  have one : bits (1 : ℤ) ≤ (w.env 0).width := r.small (x := 1) (by decide)
  have wq : Word w Q := r.data (TileCount.extend_field fit.credit)
  have wc := charge_word r fit
  have wx : bits (m 32) ≤ (w.env 0).width := h.excess ▸ wc.diff wq
  have excess := h.excess
  suffices path : Runs w settle m 5 outputCells (fun z =>
      z 135 = (remaining Q (charge c n v row) : ℤ) ∧
      z 136 = if charge c n v row ≤ Q then 1 else 0) from
    path.result fun _ fr val => ⟨h.frame fr, val.1, val.2⟩
  by_cases ok : charge c n v row ≤ Q
  · have w1 : bits (m 135) ≤ (w.env 0).width := q ▸ wq
    have w2 : bits (m 137) ≤ (w.env 0).width := h.cost ▸ wc
    apply takeFalse (r := r[32]) (k := 2) (by change ¬0 < m 32; omega) hi (by decide) wx
    apply Runs.block
    · simp [payOps, safeBlock, safeOp, Named.Op.lower, Op.instruction,
        memoryAddresses, operands, w1, w2, one]
      omega
    · simp [payOps, writesIn, Named.Op.lower, Op.writeAddress, outputCells]
    · simp [payOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
        show ctl = 256 from rfl, remaining, ok, q, h.cost, Nat.cast_sub ok]
  · apply pad (k := 1+1) _ (by decide)
    apply takeTrue (r := r[32]) (by change 0 < m 32; omega) hi wx
    apply putBit hi (by decide) (show bits (0:ℤ) ≤ 1 from Nat.zero_le _)
    simp [Finsupp.update_apply, remaining, ok, q]

theorem Input.afterScales (i : Input c n v row Q m) (fr : SameOutside scaleCells m u) :
    Input c n v row Q u :=
  ⟨(fr _ (by decide)).trans i.rank, (fr _ (by decide)).trans i.divisor,
   (fr _ (by decide)).trans i.depth, (fr _ (by decide)).trans i.credit,
   (fr _ (by decide)).trans i.mid, (fr _ (by decide)).trans i.diff⟩

/-- No scratch initialization, descriptor array, or condition on unused memory.
The arithmetic also agrees with Lean's total division convention at h = 0. -/
theorem program_run (r : Room w n (countBits B)) (fit : Fits c v row Q B)
    (i : Input c n v row Q m) :
    Runs w program m (fuel n) footprint (Result c n v row Q) := by
  apply pad _ (ticks_le c n)
  apply (scales_run r fit i).seq
  intro a fa scalesDone
  have ia := i.afterScales fa
  apply (ceiling_run r fit ia scalesDone).seq
  intro b fb rounded
  have qb := (fb 135 (by decide)).trans ia.credit
  apply (product_run r fit qb rounded).seq
  intro x fx priced
  exact settle_run r fit ((fx 135 (by decide)).trans qb) priced

/-- Every natural input is covered, by choosing the width of the data actually read. -/
theorem run_any_size (i : Input c n v row Q m) :
    Runs (localWindow n (countBits (width c v row Q)) 257) program m (fuel n)
      footprint (Result c n v row Q) :=
  program_run ⟨by change 256 < 257; decide, le_rfl⟩ (fits_width ..) i

#print axioms settle
#print axioms settle_run
#print axioms program_run
#print axioms run_any_size

end CVPRelease.Debit
