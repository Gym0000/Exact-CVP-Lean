import ExactCVP.ReleaseRectangleHalt
import ExactCVP.ReleaseRepeatRows

/-! # Charging the full resident search to the gate's exact count -/
namespace CVPRelease.Rectangle
open LinftySVP.Algorithm (Program addressBits)
open CVP.Parameters
open CVPRelease.ScheduleRAM
open FullTile (Locations)
open LinkRate (const_rate scale_rate mul_zero_rate)

variable {a b c d n w K B pc : ℕ} {J : Split.IntInput a b c d} {l : Locations}
    {Z : Program} {plan : Schedule}

def controls (w B pc : ℕ) (Z : Program) : ℕ :=
  (budget 24 (8*B)).time + (budget 8 (3*B)).time +
    (afterCap (pc+24) 0 0 0 (3*B + Arena.width B w)).time + 3*B +
    (Incumbent.finishBudget (stop (pc+24) Z)).time + 45

def factor (K w n d B pc : ℕ) (Z : Program) : ℕ :=
  controls w B pc Z + BlockVisit.factor K w n d (Arena.width B w) (pc+24+8).size Z.length

theorem controls_rate {w B : Cost} (pc : ℕ) (Z : Program) (hw : HasRate w 0)
    (hb : HasRate B 0) : HasRate (fun n j => controls (w n j) (B n j) pc Z) 0 := by
  have reg {W : Cost} (m : ℕ) (h : HasRate W 0) :
      HasRate (fun i j => (budget m (W i j)).time) 0 :=
    mul_zero_rate ((const_rate 28).add (VoteRate.power_rate (h.add (const_rate 12)) 2))
      (const_rate m)
  have init := (reg 24 (scale_rate 8 hb)).add (reg 8 (scale_rate 3 hb))
  have tail := reg 5 ((const_rate (indexWidth 0 0 0)).add
    ((scale_rate 3 hb).add (Arena.width_rate hb hw)))
  have run := init.add (tail.add (const_rate (9+addressBits (pc+24)+indexWidth 0 0 0)))
  exact ((run.add (scale_rate 3 hb)).add
    (const_rate (Incumbent.finishBudget (stop (pc+24) Z)).time)).add (const_rate 45)

theorem factor_rate {w d B : Cost} (K pc : ℕ) (Z : Program)
    (hw : HasRate w 0) (hd : HasRate d 0) (hb : HasRate B 0) :
    HasRate (fun n j => factor K (w n j) n (d n j) (B n j) pc Z) 0 :=
  (controls_rate pc Z hw hb).add (BlockVisit.factor_rate K Z.length hw hd
    (Arena.width_rate hb hw) (const_rate (pc+24+8).size))

theorem start_width (lay : FullTile.Layout l a b c d)
    (sizes : FullTile.Sizes a b c l.pad N d B) :
    prologueWidth l a b c d N ≤ 8*B ∧ indexWidth a b c ≤ 3*B := by
  have x := (Nat.size_le_size ((Nat.le_add_right ..).trans lay.ex)).trans sizes.scratch
  have y := (Nat.size_le_size ((Nat.le_add_right ..).trans lay.ey)).trans sizes.scratch
  have z := (Nat.size_le_size ((Nat.le_add_right ..).trans lay.ez)).trans sizes.scratch
  rw [prologueWidth_eq,indexWidth_eq]
  obtain ⟨_,_,_,_,_,_⟩ := sizes
  omega

theorem paid (lay : FullTile.Layout l a b c d)
    (sizes : FullTile.Sizes a b c l.pad (2^block n) d B)
    (shape : Positive a b c (2^block n)) (plan : Schedule) (w K pc : ℕ) (Z : Program) :
    let k := (Split.schedule a b c (2^block n)).length
    let bound := factor K w n d B pc Z * (Meter.tile plan n * k)
    ticks plan K w n d B pc Z.length a b c + 1 ≤ bound ∧
      price plan K w n d B pc Z a b c l + 1 ≤ bound := by
  intro k bound
  have hk : 0 < k := by unfold k; rw [← count_eq]; exact shape.count_pos
  obtain ⟨pre,idx⟩ := start_width lay sizes
  have ip := (budget_mono (n := 24) pre).2
  have bp := (budget_mono (n := 8) idx).2
  have hp := (budget_mono (n := 5)
    (show indexWidth a b c + Arena.width B w ≤ indexWidth 0 0 0 + (3*B + Arena.width B w)
      by omega)).2
  let M := visitPrice plan K w n d B (pc+24) Z.length
  have unit : 0 < Meter.tile plan n := Nat.two_pow_pos _
  have ctrl := Nat.le_mul_of_pos_right (controls w B pc Z) unit
  have total : k * (controls w B pc Z + M) ≤ bound := by
    unfold bound factor
    rw [← Nat.mul_assoc,Nat.add_mul,Nat.mul_comm _ k]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right ctrl _)
  have sub (p u v : ℕ) (small : p + u + v + 1 ≤ controls w B pc Z) :
      p + (k*(M+u) + v) + 1 ≤ bound := by
    refine le_trans ?_ total
    have absorb := Nat.mul_le_mul_left k small
    have h₁ := Nat.le_mul_of_pos_left p hk
    have h₂ := Nat.le_mul_of_pos_left (v+1) hk
    simp only [Nat.mul_add,Nat.mul_one] at absorb h₂ ⊢
    omega
  constructor
  · change 24 + (k*(8+(M+6)) + 6) + 1 ≤ _
    rw [show 8+(M+6)=M+14 by omega]
    exact sub 24 14 6 (by unfold controls; omega)
  · let first := (budget 24 (prologueWidth l a b c d (2^block n))).time
    let last := (Incumbent.finishBudget (stop (pc+24) Z)).time
    let u := (budget 8 (indexWidth a b c)).time
    let v := (afterCap (pc+24) a b c (Arena.width B w)).time
    change first + (k*(u+(M+v)) + last) + 1 ≤ _
    rw [show u+(M+v) = M+(u+v) by omega]
    apply sub
    simp only [first,u,v,last,controls,afterCap]
    omega

end CVPRelease.Rectangle

namespace CVPRelease.Rectangle
open CVP.Parameters
open Twice TileRows

/-- For one supplied charge at each occupied key, consume exactly the
same integer sum that the physical counting phase tests. The list can
include duplicate pairs and the other table can be empty. -/
theorem admitted {m n u v F : ℕ} {plan : Schedule} {C : Cleared m n} {h : Spec.Coeff n}
    {raw : List (Pair n)} (openGate : gate plan C h u v raw = true)
    (charge : Spec.Coeff n → ℕ)
    (localBill : ∀ x ∈ chosen raw, charge x ≤ F * (Meter.tile plan n *
      rectangleCount C h v (2^block n) (selectPairs raw x))) :
    ((chosen raw).map charge).sum ≤ F * (Meter.limit plan n - (u+v+raw.length)) := by
  rw [gate_eq,Meter.accept_iff] at openGate
  have remain : Meter.tile plan n * tasks C h v (2^block n) raw ≤
      Meter.limit plan n - (u+v+raw.length) := by omega
  refine le_trans ?_ (Nat.mul_le_mul_left F remain)
  rw [tasks,← List.sum_eq_foldr]
  generalize eq : chosen raw = xs
  rw [eq] at localBill
  clear eq
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,Nat.mul_add,Nat.mul_add]
    exact Nat.add_le_add (localBill x List.mem_cons_self)
      (ih (fun y hy => localBill y (List.mem_cons_of_mem x hy)))

#print axioms paid
#print axioms factor_rate
#print axioms admitted
end CVPRelease.Rectangle
