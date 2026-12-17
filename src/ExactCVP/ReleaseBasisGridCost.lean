import ExactCVP.ReleaseBasisGridFrame

/-! # Closed polynomial budgets

The address price uses the bit length of the larger of the data limit and
the relocated return PC. The polynomial majorant uses only the bit lengths
of the incoming free pointer and PC, dimensions, and the input word bound.
-/

namespace CVPRelease.BasisGrid

open LinftySVP.Algorithm (Memory State Program bits addressBits run)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open FlagLayout (Bases Layout Header)
open GramCore (Data Column)
open Spec (Basis)
open CVP.Parameters (Schedule)
open Edge (ExactRun)
open scoped RSA.Machine.Primitives

variable {a : Bases} {c : Schedule} {L m n w g : ℕ} {D : ℤ}
    {X : Data m n} {y : Column m} {A : Basis m n} {t : Fin m → ℚ}
    {s u v : Memory} {W : Window}

variable {pc : ℕ}

/-- Exact number of words between the caller's frontier and the new one,
including the trailer and skipped slots of the identity writer. -/
def extra (m n g : ℕ) :=
  n*m + n + m*n + n + m + n + (n+3) + (n+(n+3))*n +
    (2+2*(m*n)) + 2*GridRAM.count m n g

theorem frontier_eq (a : Bases) (m n g : ℕ) :
    frontier a m n g = a.free + extra m n g := by
  rw [frontier, gridBase_eq, fieldBase, BatchSetup.fields, BatchSetup.a, BatchSetup.score,
    BatchSetup.k, afterRows_eq, rowBase_eq, QueryRAM.count, extra]
  simp only [Nat.add_assoc]

theorem row_rate (m n : ℕ) : rowTicks m n = 8*((n+1)*m) + 12*(n*m) + 8*n + 41 := by
  have h := ProjectRows.rate m n 0
  simp only [Nat.zero_mul, Nat.sub_zero, Nat.add_zero] at h
  unfold rowTicks
  omega

def fieldPoly (m n w : ℕ) :=
  8*((n+1)*m) + 12*(n*m) + 8*n + 41 + (10*(n*n) + 24) + QueryRAM.tickPoly m n w

/-- This expression contains no loops or logarithms. The two variable-time
parts are the per-entry gcds and the grid scan of the normalized words. -/
def tickPoly (m n w : ℕ) :=
  fieldPoly m n w + (2*(m*n)*(7*w+29) + 6*GridRAM.exponent m n w +
    10*GridRAM.last m n w + 64)

theorem fields_bound (m n w : ℕ) : fieldTicks m n w ≤ fieldPoly m n w := by
  rw [fieldTicks, row_rate, BatchSetup.prepareTicks, ShortestRAM.unitsTicks, fieldPoly]
  have := QueryRAM.ticks_poly m n w
  omega

theorem ticks_bound (m n w : ℕ) : ticks m n w ≤ tickPoly m n w := by
  rw [ticks, gridTicks, GridRAM.ticks_eq, tickPoly]
  have := fields_bound m n w
  omega

/-- The window charge applies to the actual instruction count or to any
proved upper bound on that count. -/
def fee (a : Bases) (m n w pc fuel : ℕ) :=
  GridRAM.charge (frontier a m n w) (pc+347) (width m n w) fuel

def addrPoly (m n w f p : ℕ) := f + p + extra m n w + 349
def timePoly (m n w f p : ℕ) :=
  let b := addrPoly m n w f p
  let q := width m n w + b + 3
  (1 + 3*b + q*q) * tickPoly m n w

theorem address_bound (a : Bases) (m n w pc : ℕ) :
    addressBits (max (frontier a m n w) (pc+347)) ≤ addrPoly m n w a.free.size pc.size := by
  rw [frontier_eq, addrPoly]
  have := BatchSetup.size_add a.free (extra m n w)
  have := BatchSetup.size_add pc 347
  change Nat.size (max _ _) ≤ _
  rw [max_def]
  split <;> omega

theorem fee_eq (a : Bases) (m n w pc k : ℕ) :
    fee a m n w pc k = (window a m n w).unit (pc+347) * k :=
  (GridRAM.charge_eq (window a m n w) (pc+347) k).symm

theorem fee_poly {k : ℕ} (fuel : k ≤ ticks m n w) :
    fee a m n w pc k ≤ timePoly m n w a.free.size pc.size := by
  have addr := address_bound a m n w pc
  have dur := fuel.trans (ticks_bound m n w)
  simp only [fee, GridRAM.charge, DenomRAM.addrLen_eq, timePoly]
  gcongr

/-- Expansion of the window and time bound into polynomials built only
out of constants, addition, multiplication and a fixed square. -/
theorem polynomials (m n w f p : ℕ) :
    let d := 1 + m*(2+n*w)
    let h := d+n+(2+n+(m+w))
    let l := 2*n*h
    let e := n*m+n+m*n+n+m+n+(n+3)+(n+(n+3))*n+(2+2*(m*n))+2*(l+1)
    let b := 3*(w+(n+1)*(n+1)+(n+1)*(m+2*w)+1) + (2*w+n+m+1) +
      (m+6*n+w+2*(m*n)+n*w+h+(l+1)+2*(h+1+(2*n+1)*l)+10)
    let r := f+p+e+349
    let k := 8*((n+1)*m)+12*(n*m)+8*n+41+(10*(n*n)+24) +
      (9+m*n*(43+11*n+12*(2*w+n+m+1))) + (2*(m*n)*(7*w+29)+6*(d+n)+10*l+64)
    extra m n w = e ∧ width m n w = b ∧ tickPoly m n w = k ∧
      timePoly m n w f p = (1+3*r+(b+r+3)*(b+r+3))*k :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem Result.limit (h : Result c L a X y D A w s u) (hg : Grid.entryBits A ≤ w) :
    (u 239).toNat = a.free + extra m n (Grid.entryBits A) ∧
    (u 239).toNat ≤ a.free + extra m n w := by
  rw [h.profile.next, Int.toNat_natCast, ← frontier_eq, ← frontier_eq]
  exact ⟨rfl, frontier_mono a m n hg⟩

#print axioms extra
#print axioms fieldPoly
#print axioms tickPoly
#print axioms fee
#print axioms timePoly
#print axioms frontier_eq
#print axioms row_rate
#print axioms fields_bound
#print axioms address_bound
#print axioms fee_eq
#print axioms ticks_bound
#print axioms fee_poly
#print axioms polynomials
#print axioms Result.limit

end CVPRelease.BasisGrid
