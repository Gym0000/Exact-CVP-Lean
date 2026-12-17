import ExactCVP.ReleaseColdCacheHeader

/-! # Bounds on the original wire, uniformly over replay tapes -/
namespace CVPRelease.ColdCache

open LinftySVP.Algorithm (Memory State Program WellFormed bits run)
open CVP.Parameters (Schedule Cost HasRate Fits hot cold)
open Spec (Basis Coeff cvpBits)
open Greedy (Tapes replay)
open FlagLayout (Bases)
open CanonGate (start)
open CountGate (output)
open GridSwitch (listAt upperBase next)
open RSA.RAM.Lib (WordsAt)
open Edge (TableAt RowAt)

variable {m n g f b : ℕ} {c : Schedule} {A : Basis m n} {t : Fin m → ℚ}
  {x : Tapes n} {us : List (Coeff n)} {a : Bases} {s v : Memory}
  {z y : State} {P : Program}

open LinkRate (rank_rate length_rate const_rate mul_zero_rate scale_rate)
open FilterPrice (pointers pointers_rate)
open InputBounds (W W_rate)
variable {ρ δ : ℝ}

/-- The post-greedy wire contains the replay basis and exactly the
original target suffix. No new bound on its rational coordinates is assumed. -/
theorem wire (full : LinearIndependent ℚ A.col) (t : Fin m → ℚ) (x : Tapes n) :
    let L := (cvpBits A t).length
    (cvpBits (replay A x n).basis t).length ≤ W L + L := by
  intro L
  have basis := ((InputBounds.input full t).state x n).basisLength
  have split (B : Basis m n) :
      (cvpBits B t).length = (Spec.svpBits B).length + ∑ i, Wire.fractionLength (t i) := by
    rw [Wire.cvpBits_length, Wire.svpBits_length]
  rw [split]
  exact Nat.add_le_add basis ((Nat.le_add_left ..).trans_eq (split A).symm)

def dataBound (c : Schedule) : Cost := fun n L =>
  W L + L + pointers c n L + MoveLimits.upper n L

def cursorBound (c : Schedule) : Cost := fun n L =>
  pointerBound L n (pointers c n L)

def price (c : Schedule) (pc : ℕ) : Cost := fun n L =>
  cost L n (dataBound c n L) (pointers c n L) pc.size

def spacePrice (c : Schedule) (pc : ℕ) : Cost := fun n L => 2 * price c pc n L

theorem data_rate (fit : Fits c ρ δ) : HasRate (dataBound c) 0 :=
  ((W_rate.add length_rate).add (pointers_rate fit)).add MoveLimits.upper_rate

theorem cursor_rate (fit : Fits c ρ δ) : HasRate (cursorBound c) 0 :=
  (((pointers_rate fit).add (scale_rate 2 length_rate)).add (scale_rate 4 rank_rate)).add
    (const_rate 10)

theorem tick_rate : HasRate (fun n L => tickBound L n) 0 := by
  have r := rank_rate
  have d := length_rate
  have k := const_rate
  have a := scale_rate 22 (mul_zero_rate (mul_zero_rate r (r.add (k 1))) (d.add (k 1)))
  have b := scale_rate 18 (mul_zero_rate r (d.add (k 2)))
  have raw := ((a.add b).add (scale_rate 8 d)).add (k 53)
  exact (raw.add (scale_rate 13 ((mul_zero_rate d r).add d))).add (k 32)

theorem rate (fit : Fits c ρ δ) (pc : ℕ) : HasRate (price c pc) 0 := by
  have d := data_rate fit
  have k := const_rate
  have r := rank_rate.add (k 1)
  have addr := ((cursor_rate fit).add (k pc.size)).add (k 9)
  have gram := ((d.add (mul_zero_rate r r)).add
    (mul_zero_rate r (length_rate.add (scale_rate 2 d)))).add (k 1)
  have words := (((scale_rate 3 gram).add addr).add (k 2)).add (k 1)
  exact mul_zero_rate (((k 1).add (scale_rate 3 addr)).add (SvcRate.pow_rate words 2)) tick_rate

theorem space_rate (fit : Fits c ρ δ) (pc : ℕ) : HasRate (spacePrice c pc) 0 :=
  scale_rate 2 (rate fit pc)

/-- The two potentially expensive restores are charged by the size of
the move pointer and the signed magnitude width of the move height. -/
theorem Origin.width_le (h : Origin c A t x us a g s) (full : LinearIndependent ℚ A.col)
    (bound : (frontier c A x g).size ≤ pointers c n (cvpBits A t).length) :
    width (replay A x n).basis t s ≤ dataBound c n (cvpBits A t).length := by
  obtain ⟨lo, mid, hi⟩ := order c A x g
  have header := h.header
  have lower : output A x a ≤ g := (Nat.le_add_right ..).trans header.room
  have sizes : (output A x a).size ≤ pointers c n (cvpBits A t).length :=
    (Nat.size_le_size (lower.trans (lo.trans (mid.trans hi)))).trans bound
  have height := (MoveLimits.bounds full t x c).2.1
  rw [width, header.pointers.next, header.moveHeight, Setup.bits_nat, Setup.bits_nat]
  exact Nat.add_le_add (Nat.add_le_add (wire full t x) sizes)
    ((Setup.size_self _).trans height)

theorem Origin.charge (h : Origin c A t x us a g s) (full : LinearIndependent ℚ A.col)
    (bound : (frontier c A x g).size ≤ pointers c n (cvpBits A t).length) (pc : ℕ) :
    let f := frontier c A x g
    let L := (cvpBits A t).length
    cost m n (width (replay A x n).basis t s) f.size pc.size ≤ price c pc n L ∧
      (finish f m n).size ≤ cursorBound c n L := by
  intro f L
  have hm : m ≤ L := (InputBounds.input full t).rows
  refine ⟨cost_mono hm (h.width_le full bound) bound le_rfl, (finish_bits f m n).trans ?_⟩
  unfold cursorBound pointerBound
  have b : f.size ≤ pointers c n L := bound
  gcongr

#print axioms wire
#print axioms cursor_rate
#print axioms tick_rate
#print axioms rate
#print axioms space_rate
#print axioms Origin.charge
end CVPRelease.ColdCache
