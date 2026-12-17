import ExactCVP.ReleaseBudgetGateInit

/-! The first gate reads exactly the six input words and its own intermediates.
The signed balance and decision survive the return to the caller. -/

namespace CVPRelease.BudgetGate
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Parameters (Schedule hot)

variable {w : Window} {d : Request} {m u : Memory} {B p t : ℕ}

theorem Request.AtInput.frame (i : d.AtInput m) (fr : SameOutside writes m u) :
    d.AtInput u := by
  have same : ∀ a, 200 ≤ a → a ≤ 206 → u a = m a := by
    intro a lo hi
    apply fr
    simp [writes, firstWrites, secondWrites, scratch]
    omega
  exact ⟨(same 200 le_rfl (by decide)).trans i.n, (same 201 (by decide) (by decide)).trans i.h,
    (same 202 (by decide) (by decide)).trans i.q, (same 203 (by decide) (by decide)).trans i.u,
    (same 204 (by decide) (by decide)).trans i.v, (same 205 (by decide) (by decide)).trans i.pairs⟩

theorem CountAt.frame (i : CountAt m p t) (high : 256 < p) (fr : SameOutside writes m u) :
    CountAt u p t := by
  refine ⟨(fr _ ?_).trans i.ptr, (fr _ ?_).trans i.word⟩
  · simp [writes, firstWrites, secondWrites, scratch]
  · simp [writes, firstWrites, secondWrites, scratch]
    omega

theorem Request.Ready.frame (i : d.Ready m) (fr : SameOutside secondWrites m u) :
    d.Ready u := by
  refine ⟨i.toAtInput.frame (fr.mono Finset.subset_union_right),
    (fr _ ?_).trans i.bit, (fr _ ?_).trans i.balance⟩ <;> simp [secondWrites, scratch]

theorem balance_run (r : Room w d.n B) (fit : d.Fits B) (i : d.AtInput m)
    (pow : m 22 = ((2^d.limitExp : ℕ) : ℤ)) :
    Runs w (block balanceOps) m 6 firstWrites (fun u =>
      u 212 = (d.cap : ℤ) - d.total ∧ u 27 = (d.total : ℤ) - d.cap) := by
  have hi := r.bank
  have sumEq : m 203 + m 204 + m 205 = (d.total : ℤ) := by
    simp [i.u, i.v, i.pairs, Request.total]
  have capEq : 512 * m 22 = (d.cap : ℤ) := by simp [pow, d.cap_eq]
  have wu : bits (m 203) ≤ (w.env 0).width := i.u ▸ r.data fit.u
  have wv : bits (m 204) ≤ (w.env 0).width := i.v ▸ r.data fit.v
  have wp : bits (m 205) ≤ (w.env 0).width := i.pairs ▸ r.data fit.pairs
  have wt : bits (m 203 + m 204 + m 205) ≤ (w.env 0).width := sumEq ▸ r.total fit
  have ws : bits (m 203 + m 204) ≤ (w.env 0).width := by
    rw [i.u, i.v, ← Nat.cast_add]
    exact (r.total fit).mono (Nat.le_add_right ..)
  have wc : bits (512 * m 22) ≤ (w.env 0).width := capEq ▸ r.cap d
  have wx : bits (m 22) ≤ (w.env 0).width := by
    rw [pow]
    exact r.pow (by have := d.limitExp_le; omega)
  have k : bits (512 : ℤ) ≤ (w.env 0).width := r.small (x := 512) le_rfl
  apply Runs.block
  · simp [balanceOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, wu, wv, wp, wt, ws, wc, wx, k]
    omega
  · simp [balanceOps, writesIn, Named.Op.lower, Op.writeAddress, firstWrites, scratch]
  · simp [balanceOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, sumEq, capEq]

private theorem returnFirst (r : Room w d.n B) (fit : d.Fits B) (i : d.AtInput m)
    (bal : m 212 = (d.cap : ℤ) - d.total) (diff : m 27 = (d.total : ℤ) - d.cap) :
    Runs w (nonposBit r[210]) m 4 firstWrites d.Ready := by
  have bit := nonpos_run r[210] (E := {210, 256}) r.bank (by simp [show ctl = 256 from rfl])
    (by simp) diff ((r.total fit).diff (r.cap d))
  have sub : ({210, 256} : Finset ℕ) ⊆ firstWrites := by
    simp [Finset.insert_subset_iff, firstWrites, scratch]
  apply bit.mono sub le_rfl
  intro u fr hu
  exact ⟨i.frame ((fr.mono sub).mono Finset.subset_union_left), hu, (fr _ (by simp)).trans bal⟩

/-- A rank-only bound, independent of all measured totals. -/
def firstTicks (n : ℕ) := 5*n+17

/-- Returning run of the first gate. No pointer or block count is required. -/
theorem first_run (r : Room w d.n B) (fit : d.Fits B) (i : d.AtInput m) :
    Runs w firstGate m (firstTicks d.n) firstWrites d.Ready := by
  have sub : scratch ⊆ firstWrites := Finset.subset_union_left
  apply pad (k := 4+(d.limitExp*5+3+(6+4))) _ (by
    unfold firstTicks
    have := d.limitExp_le
    omega)
  apply (enlarge (limit_init_run r fit i) sub).seq_same
  intro a fa init
  apply (enlarge (power_run r d.limitExp_le init) sub).seq_same
  intro b fb pow
  have ib := i.frame ((fa.trans fb).mono Finset.subset_union_left)
  apply (balance_run r fit ib pow).seq_same
  intro x fx vals
  exact returnFirst r fit (ib.frame (fx.mono Finset.subset_union_left)) vals.1 vals.2

#print axioms first_run

end CVPRelease.BudgetGate
