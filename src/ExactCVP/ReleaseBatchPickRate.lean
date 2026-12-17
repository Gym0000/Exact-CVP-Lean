import ExactCVP.ReleaseBatchPick

/-! # The real batch, including the measured selector, preserves the guest rate -/
namespace CVPRelease.BatchPick
open CVP.Parameters
open LinftySVP.Algorithm (addressBits)
open SvcRate (SmallBits)
open LinkRate (const_rate scale_rate mul_zero_rate addressBits_rate)

variable {f p pc w m n k L T : Cost} {ρ : ℝ}

theorem selector_ticks (hm : HasRate m 0) (hn : HasRate n 0) (hk : HasRate k 0) :
    HasRate (fun i j => ShortestRAM.ticks (m i j) (n i j) (k i j)) 0 := by
  have bound := scale_rate 48 (mul_zero_rate (mul_zero_rate ((hn.add hk).add constant_one)
    (hm.add constant_one)) (hn.add constant_one))
  exact bound.mono fun _ _ => ShortestRAM.rate ..

theorem unit_rate (hf : SmallBits f) (hb : SmallBits pc) (hw : HasRate w 0)
    (hm : HasRate m 0) (hn : HasRate n 0) (hl : HasRate L 0) :
    HasRate (fun i j => (arena (f i j) (w i j) (m i j) (n i j) (L i j)).unit
      (pc i j+90)) 0 := by
  simp only [arena,ScoreRAM.window_price]
  have high := Dyn.maximum hf (hb.shift 90)
  have words := (constant_one.add hw).add (VoteRate.power_rate hl 2)
  have wide := ((((scale_rate 4 words).add (scale_rate 2 (addressBits_rate hn))).add
    (addressBits_rate hm)).add high).add (const_rate 5)
  exact (constant_one.add (scale_rate 3 high)).add (SvcRate.pow_rate (wide.add constant_one) 2)

theorem cap_rate (hf : SmallBits f) (hb : SmallBits pc) (hw : HasRate w 0)
    (hm : HasRate m 0) (hn : HasRate n 0) (hk : HasRate k 0) (hl : HasRate L 0) :
    HasRate (fun i j => (cap (f i j) (pc i j) (w i j) (m i j) (n i j) (k i j)
      (L i j)).time) 0 := by
  have head := mul_zero_rate ((const_rate 28).add
    (VoteRate.power_rate ((hf.add (addressBits_rate hk)).add (const_rate 12)) 2)) (const_rate 3)
  exact head.add (mul_zero_rate (unit_rate hf hb hw hm hn hl) (selector_ticks hm hn hk))

theorem rate (hr : 0 ≤ ρ) (hf : SmallBits f) (hp : SmallBits p) (hb : SmallBits pc)
    (hw : HasRate w 0) (hm : HasRate m 0) (hn : HasRate n 0) (hk : HasRate k 0)
    (hl : HasRate L 0) (ht : HasRate T ρ) (len : ℕ) :
    HasRate (fun i j => price (f i j) (p i j) (pc i j) len (w i j) (m i j) (n i j)
      (k i j) (L i j) (T i j)) ρ :=
  (Dyn.rate hr hf hp hb hk hn hl ht len).add
    ((cap_rate hf (hb.shift (137+16*len)) hw hm hn hk hl).raise hr)

theorem ticks_le (f p pc len w m n k L T : ℕ) :
    ticks n m L k T ≤ price f p pc len w m n k L T := by
  refine Nat.add_le_add (Dyn.ticks_le ..) (Nat.add_le_add ?_ ?_)
  · exact Nat.le_mul_of_pos_left _ (by omega)
  · simp only [arena,ScoreRAM.window_price]
    exact Nat.le_mul_of_pos_left _ (by unfold ScoreRAM.tickPrice; omega)

#print axioms rate
#print axioms ticks_le
end CVPRelease.BatchPick
