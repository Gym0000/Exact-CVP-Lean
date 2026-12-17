import ExactCVP.ReleaseLayerPriceScale

/-! # Pointwise charge at the live frontier -/

namespace CVPRelease.LayerPrice

open LinftySVP.Algorithm (bits)
open ForestArgs (Args)
open GramCore (Data Column)
open GramRebase (cache)
open PickScan (Fraction)
open Spec (Coeff)
open LayerTables (Context plan prefixFee)
open WindowTable (joinedWidth joinedStepPoly precisionPoly unitPoly addressPoly)
open WeightFrame (feePoly)
open ChartPack (timeBudget priceBudget widthBudget addrBudget stepBudget)

variable {w m l k N G g ch pc : ℕ} {x : Args} {p : Fraction} {D : ℤ}

/-- All ten arguments of the weight polynomial, including the original rank,
are bounded independently of the numerical child count. -/
def weights (w : ℕ) :=
  let g := GramActual.field w w w
  let prec := w + Nat.pow w 3 + 3
  let operand := 2*(4*(g+w) + 2*w + w + 2 + 2*(g+w)) + raw w + 1 + prec
  let square := 4096 * Nat.pow (2*operand+8) 2
  let quartic := square + 10*(operand+1) + Nat.pow (square + 20*(operand+1) + 2) 2 + 1
  let width := 3*g + w + w + raw w + w + w + w*w + Nat.pow w 3 + 3 + quartic
  let ticks := WindowTable.stepPoly w w w (raw w) + (w*(10*w+17) + 201*prec + 596) + 10
  unitCost (WeightFrame.addr w w w w (codeBits w)) width * ticks

def chart (w : ℕ) :=
  let J := depth w + 1
  let width := 4*(2*w + raw w + J + 16) + 6*Nat.pow w 3 + w + 91 + 3*w
  unitCost (addrBudget w J (cursor w) (codeBits w)) width * stepBudget w J (raw w) (2*w)

/-- The scalar uses natural-number powers directly. Both substitutions
are definitional equalities to the corresponding upstream prices. -/
theorem weights_formula (w : ℕ) :
    weights w = feePoly w w w w w w w w (raw w) (codeBits w) := rfl

theorem chart_formula (w : ℕ) :
    chart w = timeBudget w w (depth w + 1) (raw w) (2*w) (cursor w) (codeBits w) := rfl

/-- One scalar for all 760 instructions. Only the weight term needs to be
paid per child. The final term moves the new frontier from 113 to 146. -/
def R (w : ℕ) := prepare w + weights w + (move 4 (w + raw w) + chart w) + move 2 (cursor w)

theorem weights_dim (hm : m ≤ w) (hl : l ≤ w) {n : ℕ} (hn : n ≤ w) :
    feePoly w m l n w w w w (raw w) (codeBits w) ≤ weights w := by
  have field : GramActual.field m l w ≤ GramActual.field w w w := by
    unfold GramActual.field
    gcongr
  have prec : precisionPoly w n ≤ precisionPoly w w := by
    unfold precisionPoly
    gcongr
  have width : joinedWidth m l n w w w w (raw w) ≤ joinedWidth w w w w w w w (raw w) := by
    dsimp only [joinedWidth, WindowTable.width]
    apply Nat.add_le_add
    · gcongr
    · unfold WeightJoin.quartic
      gcongr
  rw [weights_formula]
  unfold feePoly WeightFrame.addr WeightFrame.stepPoly unitPoly addressPoly
    joinedStepPoly WindowTable.stepPoly WindowTable.cutPoly
  gcongr

theorem Bounds.weights_le {X : Data m l} {y : Column m} {xs : List (Coeff (l-k))}
    (h : Bounds x X y D g ch k G xs p pc w) (hl : l ≤ w) :
    LayerWeight.cost x X y D g ch k xs p pc ≤ prepare w + (xs.length+1)*weights w := by
  apply Nat.add_le_add h.prepare_le
  apply Nat.mul_le_mul_left
  exact (WeightFrame.fee_mono h.shape.frontier h.count (basis_le h.columns) h.denominator
    (table_le h.children) (digits_le h.shape h.numerator h.divisor)
    (offset_le h.position (j := 57) (by decide))).trans
      (weights_dim h.shape.ambient hl h.shape.original)

variable {X : Data m (15*x.d+x.tail)} {y : Column m}
    {xs : List (Coeff (15*x.d+x.tail-k))}

theorem chart_le (h : Context x p G xs.length m k)
    (b : Bounds x X y D g ch k G xs p pc w) :
    (plan x p G xs.length m k h).cost (cache D X y) (pc+523+4) ≤ chart w := by
  let a := plan x p G xs.length m k h
  have hj : a.J ≤ depth w + 1 := b.shape.j_le
  have hn : a.nOrig ≤ w := b.shape.original
  have hl := b.shape.dim
  have hb : a.rawBits ≤ raw w :=
    (plan_raw h).le.trans (digits_le b.shape b.numerator b.divisor)
  have hw := ChartPack.cacheBits_le b.current
  have hf : a.F.size ≤ cursor w := (cursor_le h b.shape b.count).1
  have hp : (pc+523+4).size ≤ codeBits w := offset_le b.position (j := 527) (by decide)
  rw [ChartPack.Plan.cost, ScalarBounds.bits_eq_size, ScalarBounds.bits_eq_size]
  rw [chart_formula]
  unfold timeBudget priceBudget
  dsimp only [addrBudget, widthBudget, stepBudget]
  gcongr

theorem suffix_le (h : Context x p G xs.length m k)
    (b : Bounds x X y D g ch k G xs p pc w) :
    LayerTables.charge (plan x p G xs.length m k h) (cache D X y) (pc+523) ≤
      move 4 (w + raw w) + chart w := by
  let a := plan x p G xs.length m k h
  have digits : bits a.num + bits a.den + 1 ≤ raw w :=
    digits_le b.shape b.numerator b.divisor
  have base : a.g.size ≤ w := b.cachePtr
  have band : a.g.size + bits a.num + bits a.den ≤ w + raw w := by omega
  exact Nat.add_le_add (transfer_le rfl band) (chart_le h b)

/-- Sharper accounting, with setup and both final transfers paid just once. -/
theorem prefix_split (h : Context x p G xs.length m k)
    (b : Bounds x X y D g ch k G xs p pc w) :
    prefixFee x p X y D g ch k G xs h pc ≤
      prepare w + (xs.length+1)*weights w + (move 4 (w + raw w) + chart w) +
        move 2 (cursor w) :=
  Nat.add_le_add (Nat.add_le_add (b.weights_le b.shape.dim) (suffix_le h b))
    (transfer_le rfl (cursor_le h b.shape b.count).2)

theorem prefix_le (h : Context x p G xs.length m k)
    (b : Bounds x X y D g ch k G xs p pc w) :
    prefixFee x p X y D g ch k G xs h pc ≤ (xs.length+1)*R w := by
  apply (prefix_split h b).trans
  rw [R, Nat.mul_add, Nat.mul_add, Nat.mul_add]
  have once (t : ℕ) : t ≤ (xs.length+1)*t := by rw [Nat.succ_mul]; omega
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (once _) le_rfl) (once _)) (once _)

#print axioms R
#print axioms weights_dim
#print axioms Bounds.weights_le
#print axioms chart_le
#print axioms suffix_le
#print axioms prefix_split
#print axioms prefix_le
end CVPRelease.LayerPrice
