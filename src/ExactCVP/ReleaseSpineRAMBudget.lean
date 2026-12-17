import ExactCVP.ReleaseSpineRAMPlacedLoop

/-! # Uniform polynomial bounds using only original field and address lengths -/

namespace CVPRelease.SpineRAM

open LinftySVP.Algorithm (addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered.Main
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LevelReuse (Cache)
open PickScan (Fraction)
open WindowStep (inputBits)

variable {n d : ℕ}

open ScalarBounds (size_add size_mul)

/-- The cache address, destination address, code limit and rank are
charged by bit length. The output area has at most six times n+1 cells. -/
def address (a d n L : ℕ) := WindowStep.addrBudget a n L + d.size

theorem address_eq (a d n L : ℕ) :
    address a d n L = 2*a.size + 5*n.size + L.size + 32 + d.size := rfl

def fieldBound (n F : ℕ) :=
  3*F + n*(24*Nat.pow (n.size+2) 4 + 4*(n.size+2) + 4)

def dataBound (n F : ℕ) := WindowStep.dataBudget (fieldBound n F) (ScalarBounds.bits n)
def steps (n F : ℕ) := ticks n (fieldBound n F)
def wordBound (n F A : ℕ) := 2*(dataBound n F + A + 2)+1
def timeBound (n F A : ℕ) := ReverseRAM.charge A (dataBound n F) (steps n F)
def extraSpace (n F A : ℕ) := (64+6*(n+1)) * (A+wordBound n F A+1)

/-- Fully expanded polynomial, with B the binary length of the rank,
F the initial maximum field width and A the address-length allowance. -/
def polynomial (n B F A : ℕ) :=
  let e := B+2
  let h := 3*F + n*(24*Nat.pow e 4 + 4*e + 4)
  let w := 7*h + e + 24*Nat.pow e 4 + 1
  let scan := 23 + 6*e + Nat.pow e 3 * (47+34*n)
  let iterations := 2 + ((n+1)*(39+scan + (20+12*(7*w+5)) + 34) + 3)
  (1+3*A+Nat.pow (36*w+16+A+3) 2)*iterations

theorem polynomial_eq (n F A : ℕ) : timeBound n F A = polynomial n n.size F A := by
  simp only [timeBound, ReverseRAM.charge, dataBound, WindowStep.dataBudget, WindowStep.width,
    fieldBound, steps, ticks, NextNorm.stepBudget, WindowStep.stepBudget, PickLoop.stepBound,
    NextNorm.workingBits, ScalarBounds.bits_eq_size, Nat.sub_zero, polynomial, Nat.pow_eq]

theorem address_le (a d n F L : ℕ) :
    addressBits (max (window a d n F).hi L) ≤ address a d n L := by
  have base := WindowStep.addr_bound a n 0 L (Nat.zero_le _)
  have len := size_add (Nat.le_succ n.size) ((show Nat.size 1 ≤ 1 by decide).trans
    (by omega : 1 ≤ n.size + 1)) (m := n) (n := 1) (a := n.size+1)
  have mul : (6*(n+1)).size ≤ 3+(n.size+1+1) :=
    size_mul (show Nat.size 6 ≤ 3 by decide) len
  have frame : (top d (n+1)).size ≤ address a d n L := by
    have h := size_add (show d.size ≤ d.size+n.size+5 by omega)
      (mul.trans (show 3+(n.size+1+1) ≤ d.size+n.size+5 by omega))
    exact h.trans (by unfold address WindowStep.addrBudget; omega)
  have reg : Nat.size 257 ≤ address a d n L :=
    (show Nat.size 257 ≤ 9 by decide).trans (by unfold address WindowStep.addrBudget; omega)
  have mx (x y B : ℕ) (hx : x.size ≤ B) (hy : y.size ≤ B) : (max x y).size ≤ B := by
    rcases le_total x y with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  have bnd : (max (WindowStep.ceiling a n 0) L).size ≤ address a d n L :=
    base.trans (Nat.le_add_right ..)
  exact mx _ _ _ (mx _ _ _ ((Nat.size_le_size (le_max_left _ L)).trans bnd)
    (mx _ _ _ frame reg)) ((Nat.size_le_size (le_max_right ..)).trans bnd)

theorem fields_le (C : Cache n) (p : Fraction) : width C p ≤ fieldBound n (inputBits C p) := by
  rw [width_eq, Spine.growth_eq]
  have h := PickScan.ell_bits n
  exact Nat.add_le_add_left (Nat.mul_le_mul_left n (Nat.add_le_add_right
    (Nat.add_le_add (Nat.mul_le_mul_left 24 (Nat.pow_le_pow_left h 4))
      (Nat.mul_le_mul_left 4 h)) 4)) _

theorem data_le (a d : ℕ) (C : Cache n) (p : Fraction) :
    (workspace a d C p).width ≤ dataBound n (inputBits C p) := by
  have := fields_le C p
  change WindowStep.dataBudget (width C p) _ ≤ _
  unfold dataBound WindowStep.dataBudget WindowStep.width
  omega

theorem ticks_le (C : Cache n) (p : Fraction) :
    ticks n (width C p) ≤ steps n (inputBits C p) := by
  have h := fields_le C p
  apply Nat.add_le_add_left
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  unfold NextNorm.stepBudget NextNorm.workingBits
  omega

theorem fee_le (a d L : ℕ) (C : Cache n) (p : Fraction) :
    (workspace a d C p).unit L * ticks n (width C p) ≤
      timeBound n (inputBits C p) (address a d n L) := by
  rw [← ReverseRAM.charge_unit]
  have addr := address_le a d n (width C p) L
  apply Nat.mul_le_mul _ (ticks_le C p)
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 3 addr) 1)
    (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add (data_le ..) addr) 3) 2)

theorem env_le (a d L : ℕ) (C : Cache n) (p : Fraction) :
    (workspace a d C p |>.env 0).width ≤ dataBound n (inputBits C p) + address a d n L + 2 := by
  simp only [Window.env, Nat.max_zero]
  exact Nat.add_le_add_right (Nat.add_le_add (data_le ..)
    ((Nat.size_le_size (le_max_left _ L)).trans (address_le ..))) 2

theorem guard_le (a d L : ℕ) (C : Cache n) (p : Fraction) :
    WindowStep.wordBudget a n L (width C p) ≤
      wordBound n (inputBits C p) (address a d n L) := by
  have data : WindowStep.dataBudget (width C p) (ScalarBounds.bits n) ≤
      dataBound n (inputBits C p) := data_le a d C p
  unfold WindowStep.wordBudget WindowStep.operandBudget wordBound address
  omega

theorem bank_card : bankWrites.card = 64 := by
  have sep : Disjoint NextNorm.writes NextNorm.reloadWrites := by
    simp only [Finset.disjoint_left, NextNorm.mem_writes, NextNorm.reloadWrites,
      Finset.mem_insert, Finset.mem_singleton]
    intros; omega
  have apart : Disjoint (NextNorm.writes ∪ NextNorm.reloadWrites)
      ({217,218,219,220} : Finset ℕ) := by
    simp only [Finset.disjoint_left, Finset.mem_union, NextNorm.mem_writes,
      NextNorm.reloadWrites, Finset.mem_insert, Finset.mem_singleton]
    intros; omega
  rw [bankWrites, Finset.card_union_of_disjoint apart, Finset.card_union_of_disjoint sep,
    NextNorm.writes_card]
  decide

theorem writes_card (high : 257 ≤ d) (k : ℕ) : (writes d k).card = 64 + 6*k := by
  have sep : Disjoint bankWrites (rg d (6*k)) := by
    apply Finset.disjoint_left.mpr
    intro r hr hit
    have := bank_low hr
    rw [mem_rg] at hit; omega
  rw [writes, Finset.card_union_of_disjoint sep, bank_card]
  simp [rg]

theorem writes_hi (a d n F : ℕ) (r : ℕ) (hr : r ∈ writes d (n+1)) :
    r ≤ (window a d n F).hi := by
  rcases mem_writes.mp hr with low | hit
  · exact (bank_low low).trans (room ..).le
  · exact hit.2.le.trans (dest_room ..)

#print axioms polynomial
#print axioms polynomial_eq
#print axioms address_le
#print axioms fee_le
#print axioms writes_card

end CVPRelease.SpineRAM
