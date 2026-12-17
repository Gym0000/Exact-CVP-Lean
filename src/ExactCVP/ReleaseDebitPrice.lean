import ExactCVP.ReleaseDebitPower

/-! # Exact rounded dimensions and price before the credit test -/

namespace CVPRelease.Debit

open CVP.BlockSearch BudgetGate
open CVP.Parameters (Schedule)
open TileCount (Rows volume side countBits)
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

variable {w : Window} {c : Schedule} {n v Q B : ℕ} {row : ℕ × ℕ} {m u : Memory}

structure Rounded (c : Schedule) (n v : ℕ) (row : ℕ × ℕ) (m : Memory) : Prop
    extends Scaled c n m where
  mid : m 27 = (blocks row.1 (side n) : ℤ)
  diff : m 28 = (blocks row.2 (side n) : ℤ)
  depth : m 29 = (blocks v (side n) : ℤ)

/-- The complete arithmetic result is observable even on a failed debit. -/
structure Priced (c : Schedule) (n v : ℕ) (row : ℕ × ℕ) (Q : ℕ) (m : Memory) : Prop
    extends Rounded c n v row m where
  count : m 31 = (volume n v row : ℤ)
  cost : m 137 = (charge c n v row : ℤ)
  excess : m 32 = (charge c n v row : ℤ) - Q

theorem ceiling_run (r : Room w n (countBits B)) (fit : Fits c v row Q B)
    (i : Input c n v row Q m) (h : Scaled c n m) :
    Runs w (block ceilingOps) m 6 roundCells (Rounded c n v row) := by
  have hi := r.bank
  have wt : bits (m 25) ≤ (w.env 0).width := h.length ▸ TileCount.side_word r
  have wb : bits (m 26) ≤ (w.env 0).width := h.bias ▸ TileCount.bias_word r
  have field {x a : ℕ} (read : m a = (x : ℤ)) (hx : x < 2^B) :
      bits (m a) ≤ (w.env 0).width ∧ bits (m a + m 26) ≤ (w.env 0).width := by
    rw [read, h.bias]
    exact ⟨r.data (TileCount.extend_field hx), TileCount.numerator_word r hx⟩
  obtain ⟨wa, na⟩ := field i.mid fit.mid
  obtain ⟨wd, nd⟩ := field i.diff fit.diff
  obtain ⟨wv, nv⟩ := field i.depth fit.depth
  apply Runs.block
  · simp [ceilingOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, wt, wb, wa, na, wd, nd, wv, nv]
    omega
  · simp [ceilingOps, writesIn, Named.Op.lower, Op.writeAddress, roundCells]
  · refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_, ?_⟩ <;>
      simp [ceilingOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
        h.length, h.bias, h.tile, i.mid, i.diff, i.depth, TileCount.ceil_eq]

theorem charge_word (r : Room w n (countBits B)) (fit : Fits c v row Q B) :
    Word w (charge c n v row) :=
  (r.pow (e := n+(B+B+B)) (by unfold countBits; omega)).mono (charge_le fit n)

/-- Three multiplications and one signed subtraction. The bound on the
first product is independent of the third factor, which may be zero. -/
theorem product_run (r : Room w n (countBits B)) (fit : Fits c v row Q B)
    (q : m 135 = (Q : ℤ)) (h : Rounded c n v row m) :
    Runs w (block productOps) m 4 productCells (Priced c n v row Q) := by
  have hi := r.bank
  have count : m 27 * m 28 * m 29 = (volume n v row : ℤ) := by
    simp [volume, h.mid, h.diff, h.depth]
  have cost : m 21 * (m 27 * m 28 * m 29) = (charge c n v row : ℤ) := by
    rw [h.tile, count, charge, Nat.cast_mul]
  have wm : bits (m 27) ≤ (w.env 0).width := h.mid ▸ TileCount.rounded_word r fit.mid
  have wd : bits (m 28) ≤ (w.env 0).width := h.diff ▸ TileCount.rounded_word r fit.diff
  have wv : bits (m 29) ≤ (w.env 0).width := h.depth ▸ TileCount.rounded_word r fit.depth
  have wa : bits (m 27 * m 28) ≤ (w.env 0).width := by
    rw [h.mid, h.diff, ← Nat.cast_mul]
    exact (r.pow (e := B+B) (by unfold countBits; omega)).mono
      (TileCount.area_le n fit.mid fit.diff)
  have wc : bits (m 27 * m 28 * m 29) ≤ (w.env 0).width := by
    rw [count]
    exact (r.pow (e := B+B+B) (by unfold countBits; omega)).mono
      (TileCount.volume_le n fit.depth ⟨fit.mid, fit.diff⟩)
  have wt : bits (m 21) ≤ (w.env 0).width := by
    rw [h.tile, tile_eq]
    exact r.pow (by have := exponent_le c n; omega)
  have wq : bits (m 135) ≤ (w.env 0).width := q ▸ r.data (TileCount.extend_field fit.credit)
  have wp : bits (m 21 * (m 27 * m 28 * m 29)) ≤ (w.env 0).width := cost ▸ charge_word r fit
  apply Runs.block
  · simp [productOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, wm, wd, wv, wa, wc, wt, wq, wp]
    omega
  · simp [productOps, writesIn, Named.Op.lower, Op.writeAddress, productCells]
  · refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
      simp [productOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
        h.length, h.bias, h.tile, h.mid, h.diff, h.depth, q, charge, volume]

theorem Priced.frame (h : Priced c n v row Q m) (fr : SameOutside outputCells m u) :
    Priced c n v row Q u :=
  ⟨⟨⟨⟨(fr _ (by decide)).trans h.length, (fr _ (by decide)).trans h.bias⟩,
    (fr _ (by decide)).trans h.tile⟩, (fr _ (by decide)).trans h.mid,
    (fr _ (by decide)).trans h.diff, (fr _ (by decide)).trans h.depth⟩,
    (fr _ (by decide)).trans h.count, (fr _ (by decide)).trans h.cost,
    (fr _ (by decide)).trans h.excess⟩

#print axioms ceiling_run
#print axioms charge_word
#print axioms product_run

end CVPRelease.Debit
