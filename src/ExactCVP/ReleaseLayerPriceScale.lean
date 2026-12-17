import ExactCVP.ReleaseLayerPriceSpace

/-! # Level, signed seed and register transfer charges -/

namespace CVPRelease.LayerPrice

open LinftySVP.Algorithm (bits bits_mul_bound)
open ForestArgs (Args)
open GramCore (Data Column)
open PickScan (Fraction)
open Spec (Coeff)
open LayerTables (Context plan)

variable {w m l k N G g ch pc : ℕ} {x : Args} {p : Fraction} {D : ℤ}
  {X : Data m l} {y : Column m} {xs : List (Coeff (l-k))}

/-- This also works at index zero, where the chart uses one level. -/
def depth (w : ℕ) := 24*(2*w)*w

def raw (w : ℕ) := 4*w + depth w + 2

def scaleWidth (w : ℕ) := 32*(40+8*w) + depth w + 4*w + 2

def scaleTicks (w : ℕ) := 4 + ((1 + (2*w*7 + 3)) + 6) +
  (12 + (3 + ((1 + (depth w*6+3))+3)))

/-- Price for a straight-line transfer, counting the initial zero write. -/
def move (steps width : ℕ) := (28 + Nat.pow (width+12) 2)*steps

/-- One RAM instruction with address budget `a` and operand budget `b`. -/
def unitCost (a b : ℕ) := 1 + 3*a + Nat.pow (b+a+3) 2

def prepare (w : ℕ) :=
  unitCost (codeBits w) (scaleWidth w) * scaleTicks w + move 10 (9*w)

theorem transfer_le {links : List Transfers.Link} {steps u : ℕ}
    (hn : links.length+1 = steps) (h : u ≤ w) :
    Transfers.price links u ≤ move steps w := by
  subst steps
  exact (ScheduleRAM.budget_mono h).2

theorem Shape.log_le (h : Shape x m k w) : x.ell ≤ 2*w :=
  x.ell_le.trans (Nat.mul_le_mul_left 2 h.original)

theorem Shape.levels_le (h : Shape x m k w) : x.levels ≤ depth w :=
  Nat.mul_le_mul (Nat.mul_le_mul_left 24 h.log_le) h.index

theorem Shape.j_le (h : Shape x m k w) : x.j+1 ≤ depth w + 1 :=
  Nat.add_le_add_right ((Nat.sub_le ..).trans h.levels_le) _

theorem power_bits (x : Args) :
    bits (PickScan.power x.n x.i : ℤ) = x.levels + 1 := by
  rw [SpineRise.power_eq, Setup.bits_nat, Nat.size_pow]
  rfl

/-- The product with the power of two is charged by its bit length.
No test on signs, gcd, or the value of the quotient is used here. -/
theorem digits_le (h : Shape x m k w) (u : bits p.num ≤ w) (v : bits p.den ≤ w) :
    LayerWeight.digits x p ≤ raw w := by
  have first := bits_mul_bound p.num p.den
  have last := bits_mul_bound (p.num*p.den) (PickScan.power x.n x.i)
  rw [power_bits] at last
  have den := bits_mul_bound p.den p.den
  have := h.levels_le
  simp only [LayerWeight.digits, SpineRise.target, raw]
  omega

theorem Shape.width_le (h : Shape x m k w) : x.width ≤ 32*(40+8*w) := by
  rw [Args.width, Args.scale_eq]
  apply Nat.mul_le_mul_left
  obtain ⟨_, hn, hl, hd, ha, hi, hb, _, hf, _⟩ := h
  omega

theorem Shape.ticks_le (h : Shape x m k w) : LayerScale.ticks x ≤ scaleTicks w := by
  have := h.log_le
  have := h.levels_le
  unfold LayerScale.ticks ForestArgs.setupTicks ForestArgs.powTicks scaleTicks
  omega

theorem scale_le (h : Shape x m k w) (u : bits p.num ≤ w) (v : bits p.den ≤ w)
    (hp : pc.size ≤ w) :
    LayerScale.price x p pc ≤ WindowTable.unitPoly (codeBits w) (scaleWidth w) * scaleTicks w := by
  have width : LayerScale.bitsFor x p ≤ scaleWidth w := by
    have := h.width_le
    have := h.levels_le
    unfold LayerScale.bitsFor scaleWidth
    omega
  have addr : (max 258 (pc+47)).size ≤ codeBits w := by
    rcases le_total 258 (pc+47) with ha | ha
    · rw [max_eq_right ha]
      exact offset_le hp (by decide)
    · rw [max_eq_left ha]
      exact (show (258:ℕ).size ≤ 11 by decide).trans (Nat.le_add_left ..)
  apply Nat.mul_le_mul _ h.ticks_le
  rw [MatVec.price_eq]
  change WindowTable.unitPoly (max 258 (pc+47)).size (LayerScale.bitsFor x p) ≤ _
  unfold WindowTable.unitPoly
  gcongr

theorem Bounds.band_le (h : Bounds x X y D g ch k G xs p pc w) :
    LayerScale.band x m k g ch xs.length D ≤ 9*w := by
  have hm := (Setup.size_self m).trans h.shape.ambient
  have hl := (Setup.size_self x.l).trans h.shape.rank
  have hk := (Setup.size_self k).trans h.shape.cut
  have hn := (Setup.size_self x.n).trans h.shape.original
  have hf := h.shape.frontier
  have hg := h.colsPtr
  have hc := h.childPtr
  have hd := h.denominator
  have ht := h.count
  unfold LayerScale.band
  omega

theorem Bounds.prepare_le (h : Bounds x X y D g ch k G xs p pc w) :
    LayerScale.charge x p m k g ch xs.length D pc ≤ prepare w :=
  Nat.add_le_add (scale_le h.shape h.numerator h.divisor h.position)
    (transfer_le rfl h.band_le)

theorem plan_raw (h : Context x p G N m k) :
    (plan x p G N m k h).rawBits = LayerWeight.digits x p := by
  simp only [ChartPack.Plan.rawBits, ScalarBounds.bits_eq_size]
  rfl

#print axioms prepare
#print axioms power_bits
#print axioms digits_le
#print axioms scale_le
#print axioms Bounds.prepare_le
end CVPRelease.LayerPrice
