import ExactCVP.ReleaseTileCount
import ExactCVP.ReleaseBudgetGate
import ExactCVP.ReleaseMeter
import ExactCVP.ReleaseSetupCounters

/-!
# Online debit for one pair of independent group counts

The two powers share a doubling loop. The countdown is in 20, the
accumulator in 21, and the unit in 23. In particular 22 remains an input
even while the powers are being formed. The only branch after those loops
tests the signed excess of the price over the available credit.
-/

namespace CVPRelease.Debit

open CVP.BlockSearch BudgetGate
open CVP.Parameters (Schedule)
open TileCount (Rows volume side countBits)
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

def exponent (c : Schedule) (n : ℕ) := 3 * (n / 10) - (n / 10) / c.h

def charge (c : Schedule) (n v : ℕ) (row : ℕ × ℕ) := Meter.tile c n * volume n v row

def remaining (Q cost : ℕ) := if cost ≤ Q then Q - cost else Q

/-- Inputs left by the caller. The two independent counts have different locations. -/
structure Input (c : Schedule) (n v : ℕ) (row : ℕ × ℕ) (Q : ℕ) (m : Memory) : Prop where
  rank : m 132 = (n : ℤ)
  divisor : m 133 = (c.h : ℤ)
  depth : m 134 = (v : ℤ)
  credit : m 135 = (Q : ℤ)
  mid : m 235 = (row.1 : ℤ)
  diff : m 22 = (row.2 : ℤ)

/-- Only the widths of the actual unsigned data are charged. -/
def width (c : Schedule) (v : ℕ) (row : ℕ × ℕ) (Q : ℕ) :=
  max (max c.h.size v.size) (max (max row.1.size row.2.size) Q.size)

structure Fits (c : Schedule) (v : ℕ) (row : ℕ × ℕ) (Q B : ℕ) : Prop where
  divisor : c.h < 2^B
  depth : v < 2^B
  mid : row.1 < 2^B
  diff : row.2 < 2^B
  credit : Q < 2^B

theorem fits_width (c : Schedule) (v : ℕ) (row : ℕ × ℕ) (Q : ℕ) :
    Fits c v row Q (width c v row Q) := by
  constructor <;> apply Nat.size_le.mp <;> unfold width <;> omega

/-- Form both countdowns. The second one is saved in register 24. -/
def initialOps : Ops :=
  [.const r[23] 10, .ediv r[20] r[132] r[23], .ediv r[25] r[20] r[133],
   .const r[23] 3, .mul r[24] r[23] r[20], .sub r[24] r[24] r[25],
   .const r[23] 1, .const r[21] 1]

def stepOps : Ops :=
  [.add r[21] r[21] r[21], .sub r[20] r[20] r[23]]

def power : Text := .whilePos r[20] (block stepOps)

def swapOps : Ops :=
  [.mul r[25] r[21] r[23], .sub r[26] r[21] r[23],
   .mul r[20] r[24] r[23], .const r[21] 1]

def scales : Text := .seq (block initialOps) (.seq power (.seq (block swapOps) power))

def ceilingOps : Ops :=
  [.add r[27] r[235] r[26], .ediv r[27] r[27] r[25],
   .add r[28] r[22] r[26], .ediv r[28] r[28] r[25],
   .add r[29] r[134] r[26], .ediv r[29] r[29] r[25]]

def productOps : Ops :=
  [.mul r[30] r[27] r[28], .mul r[31] r[30] r[29],
   .mul r[137] r[21] r[31], .sub r[32] r[137] r[135]]

def payOps : Ops := [.sub r[135] r[135] r[137], .const r[136] 1]

def settle : Text := .ifPos r[32] (.atom (.const r[136] 0)) (block payOps)

/-- Fixed returning code with no indirect memory accesses or stored rows. -/
def program : Text :=
  .seq scales (.seq (block ceilingOps) (.seq (block productOps) settle))

theorem clean : coinFree (lowered program) = true := rfl
theorem size : (lowered program).size = 42 := rfl

def loopCells : Finset ℕ := {20, 21, 256}
def scaleCells : Finset ℕ := {20, 21, 23, 24, 25, 26, 256}
def roundCells : Finset ℕ := {27, 28, 29}
def productCells : Finset ℕ := {30, 31, 32, 137}
def outputCells : Finset ℕ := {135, 136, 256}
def footprint := scaleCells ∪ (roundCells ∪ (productCells ∪ outputCells))

theorem mem_footprint {a : ℕ} :
    a ∈ footprint ↔ (20 ≤ a ∧ a ≤ 32 ∧ a ≠ 22) ∨ (135 ≤ a ∧ a ≤ 137) ∨ a = 256 := by
  simp only [footprint, scaleCells, roundCells, productCells, outputCells, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_union]
  omega

def scaleTicks (c : Schedule) (n : ℕ) :=
  8 + (n / 10 * 5 + 3 + (4 + (exponent c n * 5 + 3)))

def fuel (n : ℕ) := 2*n + 33

theorem ticks_le (c : Schedule) (n : ℕ) :
    scaleTicks c n + (6 + (4 + 5)) ≤ fuel n := by
  unfold scaleTicks fuel
  have h : exponent c n ≤ 3 * (n / 10) := Nat.sub_le ..
  omega

theorem exponent_le (c : Schedule) (n : ℕ) : exponent c n ≤ n := by
  apply (Nat.sub_le _ _).trans
  omega

theorem tile_eq (c : Schedule) (n : ℕ) : Meter.tile c n = 2 ^ exponent c n := rfl

/-- Even an unaffordable price is formed exactly. Its bit length is at
most rank plus the three input widths and one extra bit. -/
theorem charge_le {c : Schedule} {v B Q : ℕ} {row : ℕ × ℕ}
    (fit : Fits c v row Q B) (n : ℕ) :
    charge c n v row ≤ 2^(n+(B+B+B)) := by
  rw [pow_add, charge, tile_eq]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (exponent_le c n))
    (TileCount.volume_le n fit.depth ⟨fit.mid, fit.diff⟩)

theorem charge_bits (c : Schedule) (n v : ℕ) (row : ℕ × ℕ) (Q : ℕ) :
    (charge c n v row).size ≤ n + 3 * width c v row Q + 1 := by
  have h := Nat.size_le_size (charge_le (fits_width c v row Q) n)
  rw [Nat.size_pow] at h
  omega

#print axioms program
#print axioms clean
#print axioms size
#print axioms mem_footprint
#print axioms ticks_le
#print axioms charge_bits

end CVPRelease.Debit
