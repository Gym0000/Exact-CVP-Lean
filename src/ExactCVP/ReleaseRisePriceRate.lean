import ExactCVP.ReleaseRisePriceRun

/-! # Uniform substitution at the residual exponent

The two arguments of a cost are the original rank and an independent
external bit length. Neither is reindexed at the current cursor.
-/

namespace CVPRelease.RisePrice

open CVP.Parameters (Cost HasRate constant_one Schedule Fits alpha gamma cold hot)
open LinkRate (const_rate rank_rate scale_rate mul_zero_rate addressBits_rate)
open SvcRate (pow_rate)
open SpineBudget (rowLimit residual Reduction)

variable {B U G T F : Cost} {D E : ℕ → ℕ} {s ρ δ : ℝ} {c : Schedule}

theorem fields_rate (hb : HasRate B 0) : HasRate (fun n L => fields (B n L)) 0 := by
  have h := hb.add (const_rate 2)
  exact (scale_rate 3 hb).add (mul_zero_rate hb
    (((scale_rate 24 (pow_rate h 4)).add (scale_rate 4 h)).add (const_rate 4)))

theorem workBits_rate (hb : HasRate B 0) :
    HasRate (fun n L => workBits (B n L)) 0 := by
  have h := hb.add (const_rate 2)
  exact (((((scale_rate 2 (fields_rate hb)).add (scale_rate 2 hb)).add
    (scale_rate 24 h)).add (pow_rate h 3)).add (scale_rate 24 (pow_rate h 4))).add
    (const_rate 32)

theorem wordBits_rate (hb : HasRate B 0) :
    HasRate (fun n L => wordBits (B n L)) 0 :=
  ((workBits_rate hb).add (scale_rate 10 hb)).add (const_rate 12)

theorem addrBits_rate (hb : HasRate B 0) (hg : HasRate G 0) :
    HasRate (fun n L => addrBits (B n L) (G n L)) 0 :=
  (hb.add hg).add constant_one

theorem argBits_rate (hb : HasRate B 0) (hg : HasRate G 0) :
    HasRate (fun n L => argBits (B n L) (G n L)) 0 :=
  ((((const_rate 46).add (scale_rate 4 hb)).add (pow_rate (scale_rate 2 hb) 3)).add
    (addrBits_rate hb hg)).add (hb.add (const_rate 8))

theorem poly_rate (hb : HasRate B 0) : HasRate (fun n L => poly (B n L)) 0 := by
  have h := hb.add (const_rate 2)
  have boot : HasRate (fun n L => bootPrice (B n L)) 0 :=
    mul_zero_rate ((const_rate 28).add (pow_rate (hb.add (const_rate 12)) 2)) (const_rate 4)
  have jump : HasRate (fun n L => jumpPrice (B n L)) 0 :=
    ((const_rate 9).add (hb.add (const_rate 9))).add hb
  have steps : HasRate (fun n L => readSteps (B n L)) 0 :=
    ((const_rate 54).add (scale_rate 7 h)).add (scale_rate 6 (scale_rate 24 (pow_rate h 4)))
  have a := (scale_rate 3 hb).add (const_rate 25)
  have scan : HasRate (fun n L => scanPrice (B n L)) 0 :=
    (mul_zero_rate ((constant_one.add (scale_rate 3 a)).add
      (pow_rate (((workBits_rate hb).add a).add (const_rate 3)) 2)) steps).add jump
  exact boot.add (mul_zero_rate (hb.add constant_one) ((scan.add jump).add (const_rate 2)))

/-- Independent factors can be used for slot time and allocation. -/
def allowance (D : ℕ → ℕ) (U : Cost) : Cost :=
  fun n L => (rowLimit n (D n) + 1)*U n L

def fee (D : ℕ → ℕ) (B U : Cost) : Cost :=
  fun n L => (allowance D U n L + 1)*poly (B n L)

def growth (D : ℕ → ℕ) (G : Cost) : Cost :=
  fun n L => n * allowance D G n L

/-- A bit allowance for one increment, derived without using any cursor value. -/
def incrementBits (G : Cost) : Cost := fun n L => 10*n + 12 + ScalarBounds.bits (G n L)

def finalBits (B G : Cost) : Cost := fun n L => addrBits (B n L) (incrementBits G n L)

/-- A uniform signed bound for all input ports at every visit. -/
def portBits (B G : Cost) : Cost := fun n L => wordBits (B n L) + finalBits B G n L + 1

theorem increment_le {n L d g : ℕ} (hg : g ≤ (rowLimit n d+1)*G n L) :
    g.size ≤ incrementBits G n L := by
  rw [incrementBits, ScalarBounds.bits_eq_size]
  have size := ScalarBounds.size_add (rowLimit_size n d)
    ((show Nat.size 1 ≤ 1 by decide).trans (by omega))
  exact (Nat.size_le_size hg).trans (ScalarBounds.size_mul size le_rfl)

theorem increment_rate (hg : HasRate G s) : HasRate (incrementBits G) 0 := by
  unfold incrementBits
  simp only [ScalarBounds.bits_eq_size]
  exact ((scale_rate 10 rank_rate).add (const_rate 12)).add (addressBits_rate hg)

theorem finalBits_rate (hb : HasRate B 0) (hg : HasRate G s) : HasRate (finalBits B G) 0 :=
  addrBits_rate hb (increment_rate hg)

theorem portBits_rate (hb : HasRate B 0) (hg : HasRate G s) : HasRate (portBits B G) 0 :=
  ((wordBits_rate hb).add (finalBits_rate hb hg)).add constant_one

theorem one_rate (red : Reduction D E s) : HasRate (fun _ _ => 1) (1-16*s) :=
  red.rowLimit_rate.mono fun _ _ => ForestCost.rows_pos ..

theorem allowance_rate (red : Reduction D E s) (hu : HasRate U 0) :
    HasRate (allowance D U) (1-16*s) :=
  mul_zero_rate (red.rowLimit_rate.add (one_rate red)) hu

theorem fee_rate (red : Reduction D E s) (hb : HasRate B 0) (hu : HasRate U 0) :
    HasRate (fee D B U) (1-16*s) :=
  mul_zero_rate ((allowance_rate red hu).add (one_rate red)) (poly_rate hb)

theorem growth_rate (red : Reduction D E s) (hg : HasRate G 0) :
    HasRate (growth D G) (1-16*s) :=
  (mul_zero_rate (allowance_rate red hg) rank_rate).mono fun _ _ => (Nat.mul_comm ..).le

/-- Direct substitution for a measurement chosen separately at every size. -/
theorem substitute (red : Reduction D E s) (hb : HasRate B 0)
    (hu : HasRate U 0) (hg : HasRate G 0)
    (time : ∀ n L, T n L ≤ (rowLimit n (D n)+1)*U n L)
    (alloc : ∀ n L, F n L ≤ (rowLimit n (D n)+1)*G n L) :
    HasRate T (1-16*s) ∧ HasRate F (1-16*s) ∧
    HasRate (fun n L => (T n L+1)*poly (B n L)) (1-16*s) ∧
    HasRate (fun n L => n*F n L) (1-16*s) ∧
    HasRate (fun n L => addrBits (B n L) (F n L).size) 0 ∧
    HasRate (fun n L => argBits (B n L) (F n L).size) 0 := by
  have ht := (allowance_rate red hu).mono time
  have hf := (allowance_rate red hg).mono alloc
  exact ⟨ht,hf,mul_zero_rate (ht.add (one_rate red)) (poly_rate hb),
    (growth_rate red hg).mono (fun n L => Nat.mul_le_mul_left _ (alloc n L)),
    addrBits_rate hb (addressBits_rate hf),argBits_rate hb (addressBits_rate hf)⟩

/-- Addresses need only have small binary lengths. There is no required
numerical rate for the initial free pointer. -/
theorem cursor_rate {first last : Cost} (red : Reduction D E s)
    (hb : HasRate B 0) (hg : HasRate G 0)
    (init : ∀ n L, (first n L).size ≤ B n L)
    (alloc : ∀ n L, F n L ≤ (rowLimit n (D n)+1)*G n L)
    (endAddr : ∀ n L, last n L ≤ first n L + n*F n L) :
    HasRate (fun n L => (last n L).size) 0 := by
  have hf := (allowance_rate red hg).mono alloc
  refine (addrBits_rate (hb.add rank_rate) (addressBits_rate hf)).mono ?_
  intro n L
  exact address_size ((init n L).trans (Nat.le_add_right ..)) (Nat.le_add_left ..) (endAddr n L)

#print axioms allowance
#print axioms fee
#print axioms growth
#print axioms incrementBits
#print axioms finalBits
#print axioms portBits
#print axioms poly_rate
#print axioms fee_rate
#print axioms growth_rate
#print axioms substitute
#print axioms cursor_rate
end CVPRelease.RisePrice
