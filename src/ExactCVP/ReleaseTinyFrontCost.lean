import ExactCVP.ReleaseTinyFrontRun

/-!
# Exact allocation and cost of the relocated front end

The time bound counts the real prices of the instructions, including the
adapters and the address width needed to return to the host.
-/

namespace CVPRelease.TinyFront

open LinftySVP.Algorithm (bits addressBits Memory Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open GramCore (Data Column)
open FlagLayout (Bases Layout Header)
open Edge (ExactRun)
open CVP.Parameters (Schedule)

open ScalarBounds (size_add)

def increment (m n : ℕ) := 3*(n*m) + m + n*n + 5*n + 1

theorem alloc (a : Bases) (m n : ℕ) : d a m n = a.free + increment m n := by
  rw [d, RawCache.dest, RawCache.base, f_eq, q_eq, CacheRAM.cells, increment]
  ring

theorem increment_eq (a : Bases) (m n : ℕ) :
    d a m n - a.free = 3*(n*m) + m + n*n + 5*n + 1 := by
  rw [alloc, Nat.add_sub_cancel_left]
  rfl

/-- Twice the exact tick count avoids division in the triangular term. -/
theorem rate (m n : ℕ) :
    2 * ticks m n =
      43 * (n*(n+1)*(m+1)) + 76*(n*m) + 32*m + 122*n + 230 := by
  have p := ProjectRows.rate m n 0
  simp only [Nat.zero_mul, Nat.mul_zero, Nat.add_zero, Nat.sub_zero, Nat.succ_mul] at p
  have c := RawCache.tick_rate m n
  rw [Nat.mul_add n m 2, Nat.mul_two] at c
  rw [ticks, prepareTicks, rowsTicks, AdjCheck.rate]
  omega

/-- Only the bit lengths of the incoming frontier and PC enter the bound. -/
def budget (a : Bases) (m n w pc : ℕ) :=
  2*m + 3*n + w + DenomRAM.addrLen a.free + DenomRAM.addrLen pc + 15

theorem budget_eq (a : Bases) (m n w pc : ℕ) :
    budget a m n w pc = 2*m + 3*n + w + a.free.size + pc.size + 15 := by
  rw [budget, DenomRAM.addrLen_eq, DenomRAM.addrLen_eq]
  rfl

theorem dest_bits (a : Bases) (m n : ℕ) :
    (d a m n).size ≤ a.free.size + 2*m + 3*n + 14 := by
  have pr := ProjectRows.address_bound (a := a) (m := m) (w := 0) (pc := 0) (Nat.zero_le n)
  rw [ProjectRows.budgetSize_eq] at pr
  have top : (f a m n).size ≤ m + n + 0 + a.free.size + Nat.size 0 + 9 :=
    (Nat.size_le_size (le_max_left _ (0+132))).trans pr
  have last := RawCache.dest_bits (f a m n) m n
  rw [show Nat.size 0 = 0 from rfl] at top
  unfold d
  omega

theorem address_bound (a : Bases) (m n w pc : ℕ) :
    addressBits (max (d a m n) (pc+358)) ≤ budget a m n w pc := by
  rw [budget_eq]
  have code : (pc+358).size ≤ pc.size+9+1 :=
    size_add (by omega) ((by decide : Nat.size 358 ≤ 9).trans (by omega))
  rcases le_total (d a m n) (pc+358) with le | le
  · rw [max_eq_right le]
    exact code.trans (by omega)
  · rw [max_eq_left le]
    exact (dest_bits a m n).trans (by omega)

theorem ticks_bound {m n B : ℕ} (big : m+n+15 ≤ B) : ticks m n ≤ 25*B^3 := by
  have sq : n*m ≤ B^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  have cube : n*(n+1)*(m+1) ≤ B^3 := by
    rw [pow_succ, pow_two]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have sq15 : 15*B ≤ B^2 :=
    (Nat.mul_le_mul_right B (show 15 ≤ B by omega)).trans_eq (pow_two _).symm
  have cube15 : B^2*15 ≤ B^3 :=
    (Nat.mul_le_mul_left (B^2) (show 15 ≤ B by omega)).trans_eq (pow_succ _ 2).symm
  have := rate m n
  omega

theorem operand_bound (a : Bases) (m n w pc : ℕ) :
    ((window a m n w).env (pc+358)).width + 1 ≤ 8*(budget a m n w pc)^2 := by
  let B := budget a m n w pc
  have addr := address_bound a m n w pc
  have big : m+n+w+15 ≤ B := by unfold B budget; omega
  have sq : B ≤ B^2 := Nat.le_self_pow (by decide) _
  have scale := CacheRAM.field_bound m n w
  have dim : (m+n+w+2)^2 ≤ B^2 := Nat.pow_le_pow_left (by omega) _
  change 3*GramActual.field m n w + addressBits (max (d a m n) (pc+358)) + 2 + 1 ≤ 8*B^2
  omega

theorem unit_bound (a : Bases) (m n w pc : ℕ) :
    (window a m n w).unit (pc+358) ≤ 68*(budget a m n w pc)^4 := by
  let B := budget a m n w pc
  have addr := address_bound a m n w pc
  have big : 15 ≤ B := by unfold B budget; omega
  have fourth : B ≤ B^4 := Nat.le_self_pow (by decide) _
  change 1 + 3*addressBits (max (d a m n) (pc+358)) +
      (((window a m n w).env (pc+358)).width + 1)^2 ≤ 68*B^4
  exact (Nat.add_le_add (show 1 + 3*addressBits (max (d a m n) (pc+358)) ≤ 4*B^4 by omega)
    (Nat.pow_le_pow_left (operand_bound a m n w pc) 2)).trans_eq (by unfold B; ring)

/-- Computable upper bound using the actual larger of memory and code addresses. -/
def fee (a : Bases) (m n w pc : ℕ) :=
  let b := DenomRAM.addrLen (max (d a m n) (pc+358))
  let x := 3*GramActual.field m n w + b + 3
  (1 + 3*b + x*x) * ticks m n

theorem fee_eq (a : Bases) (m n w pc : ℕ) :
    fee a m n w pc = (window a m n w).unit (pc+358) * ticks m n := by
  simp only [fee, DenomRAM.addrLen_eq]
  rw [← pow_two]
  rfl

theorem fee_poly (a : Bases) (m n w pc : ℕ) :
    fee a m n w pc ≤ 1700 * (2*m+3*n+w+a.free.size+pc.size+15)^7 := by
  rw [← budget_eq, fee_eq]
  have big : m+n+15 ≤ budget a m n w pc := by unfold budget; omega
  exact (Nat.mul_le_mul (unit_bound a m n w pc) (ticks_bound big)).trans_eq (by ring)

#print axioms increment
#print axioms ticks
#print axioms budget
#print axioms fee
#print axioms increment_eq
#print axioms rate
#print axioms ticks_bound
#print axioms operand_bound
#print axioms fee_eq
#print axioms fee_poly
end CVPRelease.TinyFront
