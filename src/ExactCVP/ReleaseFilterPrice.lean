import ExactCVP.ReleaseFilterWidths

/-! # Both physical scans have rate zero from the original wire length -/
namespace CVPRelease.FilterPrice
open CVP.Parameters (Schedule Fits Cost HasRate hot cold)
open LinftySVP.Algorithm (Program State addressBits)
open Spec (Basis cvpBits)
open Greedy (replay Tapes)
open LinkRate (rank_rate length_rate const_rate scale_rate mul_zero_rate)
open FilterWidths (top grid count width count_rate width_rate)
open AfterStream (limit limit_rate)
open Setup (size_self)

def pointers (c : Schedule) (n L : ℕ) := limit c n L + 4*count n L + 66

def addresses (c : Schedule) (pc n L : ℕ) :=
  2*limit c n L + 5*n + pc + 32 + pointers c n L + n + 6

def steps (n L : ℕ) :=
  13 + count n L * (36 + PickLoop.stepBound n n)

def cost (c : Schedule) (pc : ℕ) : Cost := fun n L =>
  ReverseRAM.charge (addresses c pc n L) (WindowStep.dataBudget (width n L) n)
    (steps n L + (4 + steps n L))

variable {m n L a b j pc : ℕ} {A : Basis m n} {t : Fin m → ℚ} {x : Tapes n}
    {c : Schedule} {ρ δ : ℝ}

theorem pointers_rate (fit : Fits c ρ δ) : HasRate (pointers c) 0 :=
  ((limit_rate fit).add (scale_rate 4 count_rate)).add (const_rate 66)

theorem steps_rate : HasRate steps 0 := by
  have r := rank_rate
  have k := const_rate
  have q := r.add (k 2)
  have p := ((k 23).add (scale_rate 6 q)).add (mul_zero_rate
    (SvcRate.pow_rate q 3) ((k 47).add (scale_rate 34 r)))
  exact (k 13).add (mul_zero_rate count_rate ((k 36).add p))

theorem rate (fit : Fits c ρ δ) (pc : ℕ) : HasRate (cost c pc) 0 := by
  have r := rank_rate
  have k := const_rate
  have a : HasRate (addresses c pc) 0 :=
    ((((((scale_rate 2 (limit_rate fit)).add (scale_rate 5 r)).add (k pc)).add (k 32)).add
      (pointers_rate fit)).add r).add (k 6)
  have q := r.add (k 2)
  have h := (((scale_rate 7 width_rate).add q).add (scale_rate 24 (SvcRate.pow_rate q 4))).add (k 1)
  have f := (scale_rate 36 h).add (k 16)
  have ticks := steps_rate.add ((k 4).add steps_rate)
  exact mul_zero_rate (((k 1).add (scale_rate 3 a)).add
    (SvcRate.pow_rate ((f.add a).add (k 3)) 2)) ticks

theorem offset (cap : b.size ≤ limit c n L) (rows : j ≤ count n L)
    {i : ℕ} (hi : i ≤ 4*j + 64) : (b+i).size ≤ pointers c n L := by
  exact (ClipRAM.sum_width b i).trans (by have := size_self i;unfold pointers;omega)

theorem comparison (cap : b.size ≤ limit c n L) (rows : j ≤ count n L)
    (low : a ≤ b) (pc : ℕ) :
    GridFilter.addresses a (b+2*j+64) (max (hot c n) (cold c n)) n pc ≤
      addresses c pc n L := by
  have ba := (Nat.size_le_size low).trans cap
  have addr : (b+2*j+64).size ≤ pointers c n L := by
    rw [Nat.add_assoc]
    exact offset cap rows (by omega)
  have dep : (max (hot c n) (cold c n)).size ≤ n :=
    (size_self _).trans (max_le (MoveCount.hot_le c n) ((GridArgs.nested c n).1.trans
      ((GridArgs.nested c n).2.1.trans (MoveCount.hot_le c n))))
  have rank := size_self n
  have label := size_self pc
  unfold GridFilter.addresses WindowStep.addrBudget addresses
  gcongr

theorem fee (full : LinearIndependent ℚ A.col)
    (cap : b.size ≤ limit c n (cvpBits A t).length) (low : a ≤ b) (x : Tapes n) (pc : ℕ) :
    GridFilter.dualFee a b (hot c n) (cold c n) n pc (GridFilter.fields (top A t x) (grid A x))
      (grid A x).length ≤ cost c pc n (cvpBits A t).length := by
  obtain ⟨rows,fields⟩ := FilterWidths.grid_bound full t x
  have loc := comparison cap rows low pc
  have bits := size_self n
  simp only [GridFilter.dualFee,cost,ReverseRAM.charge,WindowStep.dataBudget,WindowStep.width,
    GridFilter.dualTicks,GridFilter.ticks,GridFilter.each,PickLoop.stepBound,steps,
    ScalarBounds.bits_eq_size,Nat.pow_eq]
  gcongr

#print axioms pointers_rate
#print axioms rate
#print axioms comparison
#print axioms fee
end CVPRelease.FilterPrice
