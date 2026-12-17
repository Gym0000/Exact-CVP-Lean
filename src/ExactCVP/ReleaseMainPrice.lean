import ExactCVP.ReleaseLargeGate
import ExactCVP.ReleaseBasisGrid
import ExactCVP.ReleaseMoveCount

/-! # Uniform grid and movement setup costs in the original wire length -/
namespace CVPRelease.MainPrice
open CVP.Parameters (Cost HasRate Schedule)
open LinkRate (const_rate length_rate rank_rate mul_zero_rate)
open InputBounds (W W_rate)
open GramRebase (stageWidth stage_rate)
open FlagLayout (Bases)
open Spec (cvpBits Basis)
open LinftySVP.Algorithm (Program)

def space (n L : ℕ) := Update.ceiling n L + BasisGrid.extra L n (stageWidth L)
def grid (pc : ℕ) : Cost := fun n L =>
  BasisGrid.timePoly L n (stageWidth L) (Update.ceiling n L) pc
def setup (c : Schedule) (pc : ℕ) : Cost := fun n L =>
  MoveCount.timeBudget L n (W L) c.q.size (space n L) pc

variable {m n L cap pc : ℕ} {a : Bases} {c : Schedule}

theorem room (hm : m ≤ L) (ha : a.free ≤ Update.ceiling n L)
    {g : ℕ} (hg : g ≤ stageWidth L) :
    BasisGrid.frontier a m n g ≤ space n L := by
  rw [BasisGrid.frontier_eq,space]
  simp only [BasisGrid.extra,GridRAM.count,GridRAM.last,Grid.steps,Grid.matrixHeight,
    Grid.height,Grid.denomBits]
  gcongr

theorem grid_le (hm : m ≤ L) (ha : a.free ≤ Update.ceiling n L) :
    BasisGrid.timePoly m n (stageWidth L) a.free.size pc.size ≤ grid pc n L := by
  have h := (Nat.size_le.mpr Nat.lt_two_pow_self).trans ha
  have hp : pc.size ≤ pc := Nat.size_le.mpr Nat.lt_two_pow_self
  unfold grid
  rw [(BasisGrid.polynomials ..).2.2.2,(BasisGrid.polynomials ..).2.2.2]
  gcongr

theorem setup_le (hm : m ≤ L) (ha : cap ≤ space n L) :
    MoveCount.timeBudget m n (W L) c.q.size cap.size pc.size ≤ setup c pc n L := by
  have h := (Nat.size_le.mpr Nat.lt_two_pow_self).trans ha
  have hp : pc.size ≤ pc := Nat.size_le.mpr Nat.lt_two_pow_self
  simp only [setup,MoveCount.timeBudget,MoveCount.addrBudget,
    (MoveCount.polynomials ..).1,(MoveCount.polynomials _ _ _ 0).2]
  gcongr

variable {w : Cost}

theorem denom (h : HasRate w 0) :
    HasRate (fun n L => Grid.denomBits L n (w n L)) 0 :=
  (const_rate 1).add (mul_zero_rate length_rate ((const_rate 2).add (mul_zero_rate rank_rate h)))

theorem height (h : HasRate w 0) :
    HasRate (fun n L => Grid.matrixHeight L n (w n L)) 0 :=
  ((denom h).add rank_rate).add (((const_rate 2).add rank_rate).add (length_rate.add h))

theorem last (h : HasRate w 0) :
    HasRate (fun n L => GridRAM.last L n (w n L)) 0 :=
  mul_zero_rate (mul_zero_rate (const_rate 2) rank_rate) (height h)

theorem word (h : HasRate w 0) :
    HasRate (fun n L => GridRAM.wordBound L n (w n L)) 0 := by
  have k := const_rate
  have r := rank_rate
  have l := length_rate
  have a := (((l.add (mul_zero_rate (k 6) r)).add h).add
    (mul_zero_rate (k 2) (mul_zero_rate l r))).add (mul_zero_rate r h)
  have z := ((height h).add (k 1)).add
    (mul_zero_rate ((mul_zero_rate (k 2) r).add (k 1)) (last h))
  exact (((a.add (height h)).add ((last h).add (k 1))).add (mul_zero_rate (k 2) z)).add (k 10)

theorem extra (h : HasRate w 0) :
    HasRate (fun n L => BasisGrid.extra L n (w n L)) 0 := by
  have k := const_rate
  have r := rank_rate
  have l := length_rate
  have a := (((((mul_zero_rate r l).add r).add (mul_zero_rate l r)).add r).add l).add r
  have j := r.add (k 3)
  have b := ((a.add j).add (mul_zero_rate (r.add j) r)).add
    ((k 2).add (mul_zero_rate (k 2) (mul_zero_rate l r)))
  exact b.add (mul_zero_rate (k 2) ((last h).add (k 1)))

theorem space_rate : HasRate space 0 := Update.ceiling_rate.add (extra stage_rate)

theorem grid_rate (pc : ℕ) : HasRate (grid pc) 0 := by
  have k := const_rate
  have r := rank_rate
  have l := length_rate
  have b := (((Update.ceiling_rate.add (k pc)).add (extra stage_rate)).add (k 349))
  have w := stage_rate
  have d := r.add (k 1)
  have h := ((w.add (mul_zero_rate d d)).add
    (mul_zero_rate d (l.add (mul_zero_rate (k 2) w)))).add (k 1)
  have fields := (((mul_zero_rate (k 2) w).add r).add l).add (k 1)
  have a := (((((mul_zero_rate (k 3) h).add fields).add (word w)).add b).add (k 3))
  have t := (((mul_zero_rate (k 8) (mul_zero_rate d l)).add
    (mul_zero_rate (k 12) (mul_zero_rate r l))).add (mul_zero_rate (k 8) r)).add (k 41)
  have q := (k 9).add (mul_zero_rate (mul_zero_rate l r)
    (((k 43).add (mul_zero_rate (k 11) r)).add (mul_zero_rate (k 12) fields)))
  have tick := (t.add ((mul_zero_rate (k 10) (mul_zero_rate r r)).add (k 24))).add q
  have scan := mul_zero_rate (mul_zero_rate (k 2) (mul_zero_rate l r))
    ((mul_zero_rate (k 7) w).add (k 29))
  have fin := ((scan.add (mul_zero_rate (k 6) ((denom w).add r))).add
    (mul_zero_rate (k 10) (last w))).add (k 64)
  exact mul_zero_rate (((k 1).add (mul_zero_rate (k 3) b)).add (mul_zero_rate a a)) (tick.add fin)

theorem setup_rate (c : Schedule) (pc : ℕ) : HasRate (setup c pc) 0 := by
  have k := const_rate
  have r := rank_rate
  have l := length_rate
  have w := W_rate
  have u := word w
  have h := mul_zero_rate r ((w.add u).add (k 2))
  have wide := ((((mul_zero_rate (k 4) u).add (mul_zero_rate (k 6) h)).add
    (mul_zero_rate (k 132) r)).add (k c.q.size)).add (k 100)
  have cells := mul_zero_rate (k 2) (mul_zero_rate l r)
  have b := (((space_rate.add cells).add (k 3)).add (k pc)).add (k 156)
  have a := (wide.add b).add (k 3)
  have scan := mul_zero_rate cells ((mul_zero_rate (k 7) w).add (k 30))
  have tick := ((((scan.add (mul_zero_rate (k 7) l)).add (mul_zero_rate (k 799) r)).add
      (mul_zero_rate (k 13) h)).add (k 100))
  have e (n L : ℕ) := (MoveCount.polynomials L n (W L) 0).2
  unfold setup MoveCount.timeBudget
  simp only [e]
  exact mul_zero_rate (((k 1).add (mul_zero_rate (k 3) b)).add (mul_zero_rate a a)) tick

#print axioms space_rate
#print axioms grid_rate
#print axioms setup_rate
end CVPRelease.MainPrice
