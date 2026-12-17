import ExactCVP.ReleaseProjectRowsRun

/-!
# Relocated bit cost

The address term uses the larger of the last PC and the data frontier.
A uniform degree-seven polynomial pays for all cuts at every relocation.
-/

namespace CVPRelease.ProjectRows

open LinftySVP.Algorithm (addressBits)
open LinftySVP.Layered.Main (Window)
open FlagLayout (Bases)
open ScalarBounds (size_add size_mul)

variable {a : Bases} {m n k pc w S : ℕ}

/-- Exact instruction count, including both loop exits of the transpose,
the cut exit and all thirteen register instructions. -/
theorem rate (m n k : ℕ) :
    2 * ticks m n k = 16*((n+1)*m) +
      k*(2*(n-k)+k+1)*(23*m+17) + 2*k*(10*m+25) +
      24*((n-k)*m) + 16*(n-k) + 74 := by
  rw [ticks_eq]
  have := CutGram.rate m n k
  omega

/-- The unused suffix costs at most a full transpose. The cut count is
bounded by the full Gram computation with its extra decrements. -/
theorem ticks_bound (hk : k ≤ n) (big : m+n+3 ≤ S) : ticks m n k ≤ 100*S^3 := by
  have count := (CutGram.uniform_ticks m hk).1
  rw [← CutGram.full_ticks] at count
  have full := CutGram.rate m n n
  rw [Nat.sub_self, Nat.mul_zero, Nat.zero_add] at full
  have rect : (n+1)*m ≤ S^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  have pairs : n*(n+1) ≤ S^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  have batch : n*(n+1)*(23*m+17) ≤ 23*S^3 :=
    (Nat.mul_le_mul pairs (show 23*m+17 ≤ 23*S by omega)).trans_eq (by ring)
  have overhead : 2*n*(10*m+25) ≤ 20*S^2 :=
    (Nat.mul_le_mul (show 2*n ≤ 2*S by omega)
      (show 10*m+25 ≤ 10*S by omega)).trans_eq (by ring)
  have small : (n-k)*m ≤ S^2 := (Nat.mul_le_mul_right m (by omega : n-k ≤ n+1)).trans rect
  have sq : S ≤ S^2 := Nat.le_self_pow (by decide) _
  have cube : S^2 ≤ S^3 := Nat.pow_le_pow_right (by omega) (by decide)
  rw [ticks_eq]
  omega

/-- Only the bit lengths of the frontier and entry PC enter the size
parameter. The packed source lies below the frontier. -/
def budgetSize (a : Bases) (m n w pc : ℕ) :=
  m + n + w + DenomRAM.addrLen a.free + DenomRAM.addrLen pc + 9

theorem budgetSize_eq (a : Bases) (m n w pc : ℕ) :
    budgetSize a m n w pc = m + n + w + a.free.size + pc.size + 9 := by
  rw [budgetSize, DenomRAM.addrLen_eq, DenomRAM.addrLen_eq]
  rfl

theorem address_bound (hk : k ≤ n) :
    addressBits (max (frontier a m n k) (pc+132)) ≤ budgetSize a m n w pc := by
  rw [budgetSize_eq]
  have rows : m.size ≤ m := Nat.size_le.mpr Nat.lt_two_pow_self
  have cols : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  have left : (n-k).size ≤ n := (Nat.size_le_size (Nat.sub_le n k)).trans cols
  have rect := size_mul cols rows
  have rest := size_mul left rows
  have slab : (words m (n-k)).size ≤ n+m+1 := size_add rest (left.trans (by omega))
  have target : (a.free+n*m).size ≤ a.free.size+n+m+1 :=
    size_add (by omega) (by omega)
  have out : (q a m n k).size ≤ a.free.size+n+m+1+1 := by
    rw [q_eq a m hk]
    exact size_add target (by omega)
  have top : (frontier a m n k).size ≤ a.free.size+n+m+1+1+1 :=
    size_add out (by omega)
  have code : (pc+132).size ≤ pc.size+8+1 :=
    size_add (by omega) ((by decide : Nat.size 132 ≤ 8).trans (by omega))
  change (max (frontier a m n k) (pc+132)).size ≤ _
  rcases le_total (frontier a m n k) (pc+132) with h | h
  · rw [max_eq_right h]
    omega
  · rw [max_eq_left h]
    omega

/-- A bound on a single instruction price, including effective addresses. -/
theorem unit_bound (hk : k ≤ n) :
    (window a m n k w).unit (pc+132) ≤ 68 * (budgetSize a m n w pc)^4 := by
  let B := budgetSize a m n w pc
  let d := addressBits (max (frontier a m n k) (pc+132))
  have addr : d ≤ B := address_bound hk
  have big : m+n+w+9 ≤ B := by unfold B budgetSize; omega
  have sq : B ≤ B^2 := Nat.le_self_pow (by decide) _
  have fourth : B ≤ B^4 := Nat.le_self_pow (by decide) _
  have scale := CacheRAM.field_bound m n w
  have dim : (m+n+w+2)^2 ≤ B^2 := Nat.pow_le_pow_left (by omega) _
  have word : 3*GramActual.field m n w + d + 3 ≤ 8*B^2 := by omega
  change 1 + 3*d + (3*GramActual.field m n w + d + 3)^2 ≤ 68*B^4
  exact (Nat.add_le_add (show 1+3*d ≤ 4*B^4 by omega)
    (Nat.pow_le_pow_left word 2)).trans_eq (by ring)

/-- Executable charge at the actual entry PC. -/
def fee (a : Bases) (m n k w pc : ℕ) :=
  let d := DenomRAM.addrLen (max (frontier a m n k) (pc+132))
  let b := 3*GramActual.field m n w + d + 3
  (1 + 3*d + b*b) * ticks m n k

theorem fee_eq (a : Bases) (m n k w pc : ℕ) :
    fee a m n k w pc = (window a m n k w).unit (pc+132) * ticks m n k := by
  rw [← QueryRAM.charge_eq, QueryRAM.charge, pow_two]
  rfl

theorem fee_poly (hk : k ≤ n) :
    fee a m n k w pc ≤ 6800 * (m+n+w+a.free.size+pc.size+9)^7 := by
  rw [← budgetSize_eq, fee_eq]
  have big : m+n+3 ≤ budgetSize a m n w pc := by unfold budgetSize; omega
  exact (Nat.mul_le_mul (unit_bound hk) (ticks_bound hk big)).trans_eq (by ring)

#print axioms rate
#print axioms ticks_bound
#print axioms budgetSize
#print axioms address_bound
#print axioms unit_bound
#print axioms fee
#print axioms fee_eq
#print axioms fee_poly
end CVPRelease.ProjectRows
