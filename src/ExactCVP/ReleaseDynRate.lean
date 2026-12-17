import ExactCVP.ReleaseDynPhysical
import ExactCVP.ReleaseSvcRate

/-! # Preserving the input solver rate at a dynamic repetition count -/
namespace CVPRelease.Dyn
open CVP.Parameters
open LinkRate (scale_rate const_rate mul_zero_rate addressBits_rate)
open SvcRate (SmallBits)
open LinftySVP.Algorithm (addressBits)

variable {F p pc k w x t rank : Cost} {ρ : ℝ}

theorem short (hf : SmallBits F) :
    HasRate (fun i L => ShortBits.width (F i L)) 0 := by
  simp only [ShortBits.width_eq]
  exact hf

theorem maximum (hf : SmallBits F) (hb : SmallBits pc) :
    SmallBits (fun i L => max (F i L) (pc i L)) := by
  refine (hf.add hb).mono ?_
  intro i L
  dsimp only
  rcases le_total (F i L) (pc i L) with le|le
  · rw [max_eq_right le]; exact Nat.le_add_left ..
  · rw [max_eq_left le]; exact Nat.le_add_right ..

theorem init_rate (hf : SmallBits F) (hb : SmallBits pc) :
    HasRate (fun i L => SVPBoost.blockPrice (F i L) (pc i L)) 0 := by
  have u := short (maximum hf hb)
  have b := (((const_rate 0).add u).add (const_rate 2)).add (const_rate 1)
  exact (constant_one.add (scale_rate 3 u)).add (mul_zero_rate b b)

theorem store_rate (hf : SmallBits F) (hb : SmallBits pc) (hk : HasRate k 0)
    (hw : HasRate w 0) (hn : HasRate rank 0) :
    HasRate (fun i L => ShotStore.price (F i L) (pc i L) (k i L) (w i L) (rank i L)) 0 := by
  have u := short (maximum hf (hb.shift 18))
  have b := ((((short (addressBits_rate hk)).add hw).add u).add (const_rate 2)).add constant_one
  have ticks : HasRate (fun i L => ShotStore.ticks (rank i L)) 0 := by
    simp only [ShotStore.ticks_eq]
    exact (scale_rate 9 hn).add (const_rate 8)
  exact mul_zero_rate ((constant_one.add (scale_rate 3 u)).add (mul_zero_rate b b)) ticks

theorem shot_rate (hr : 0 ≤ ρ) (hf : SmallBits F) (hp : SmallBits p) (hb : SmallBits pc)
    (hk : HasRate k 0) (hn : HasRate rank 0) (hw : HasRate x 0) (ht : HasRate t ρ) (len : ℕ) :
    HasRate (fun i L => ShotStore.shotPrice (F i L) (p i L) (pc i L) len (k i L)
      (rank i L) (x i L) (t i L)) ρ := by
  have first := SvcRate.price_rate_of_bits hr hf hp hb hw ht len
  have here := (hb.shift (115+16*len)).shift 1
  have small : HasRate (fun i L => ShortBits.cap (x i L) / 2) 0 :=
    (SvcRate.cap_rate hw).mono (fun _ _ => Nat.div_le_self ..)
  simp only [ShotStore.shotPrice,SVPBoost.callPrice_eq,ShotStore.tailPrice]
  exact first.add (((init_rate hf here).add (store_rate hf here hk small hn)).raise hr)

theorem rate (hr : 0 ≤ ρ) (hf : SmallBits F) (hp : SmallBits p) (hb : SmallBits pc)
    (hk : HasRate k 0) (hn : HasRate rank 0) (hw : HasRate x 0) (ht : HasRate t ρ) (len : ℕ) :
    HasRate (fun i L => price (F i L) (p i L) (pc i L) len (k i L)
      (rank i L) (x i L) (t i L)) ρ := by
  have save := mul_zero_rate (init_rate hf (hb.shift 2)) (const_rate 2)
  have per := shot_rate hr hf hp (hb.shift 2) hk hn hw ht len
  have back := ((const_rate 8).add (hb.shift 2)).add (addressBits_rate hk)
  have main := hk.mul (per.add (back.raise hr))
  rw [zero_add] at main
  exact (save.raise hr).add main

theorem ticks_le (F p pc len k n l t : ℕ) :
    ticks n l t k ≤ price F p pc len k n l t := by
  have one (i : ℕ) : 1 ≤ SVPBoost.blockPrice F i := by simp only [SVPBoost.blockPrice]; omega
  have service := SvcRate.ticks_le_price F p (pc+2) len l t
  rw [← SVPBoost.callPrice_eq] at service
  have copy : ShotStore.ticks n ≤ ShotStore.price F (pc+2+(115+16*len)+1) k
      (ShortBits.cap l / 2) n :=
    Nat.le_mul_of_pos_left _ (by omega)
  refine Nat.add_le_add (Nat.le_mul_of_pos_left _ (one _)) (Nat.mul_le_mul_left k ?_)
  have reload := one (pc+2+(115+16*len)+1)
  simp only [cap,ShotStore.shotTicks,ShotStore.shotPrice,ShotStore.tailPrice,jumpPrice]
  omega

end CVPRelease.Dyn
