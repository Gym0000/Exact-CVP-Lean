import ExactCVP.ReleaseOrigMeterBudget

/-!
# Uniform scalar factors and complete rates

The width of the old frontier and the host length can be supplied by
arbitrary finite rates. Their numerical values are absent from the cell
increment. The schedule saving on the shared prefix is kept separately.
-/

namespace CVPRelease.OrigMeter

open CVP.Parameters (Cost HasRate constant_one)
open LinkRate (rank_rate const_rate scale_rate mul_zero_rate addressBits_rate)
open SpineBudget (Reduction rowLimit listVolume)
open LayerPrice (cursor prepare weights chart move raw)
open TreeTailRate (arenaUnit)

variable {W V A B U H G P L : Cost} {r s t u : ℝ} {d a : ℕ → ℕ}

theorem readerWidth_rate (hw : HasRate W 0) :
    HasRate (fun n l => readerWidth n (W n l)) 0 :=
  ((hw.add (TreeTailRate.pow_rate (scale_rate 2 rank_rate) 3)).add
    SpineBudget.levelLimit_rate).add
      (((scale_rate 8 rank_rate).add SpineBudget.confidence_rate).add (const_rate 5))

theorem spaceWidth_rate (hw : HasRate W 0) :
    HasRate (fun n l => spaceWidth n (W n l)) 0 :=
  (readerWidth_rate hw).add (HeadRate.Poly.tape.rate (readerWidth_rate hw))

theorem reserveFactor_rate (hw : HasRate W 0) :
    HasRate (fun n l => arenaUnit (spaceWidth n (W n l))) 0 :=
  TreeTailRate.arenaUnit_rate (spaceWidth_rate hw)

theorem siteWidth_rate (hh : HasRate H r) (hg : HasRate G s)
    (hp : HasRate P t) (hl : HasRate L u) :
    HasRate (fun n l => siteWidth (H n l) (G n l) (P n l) (L n l)) 0 := by
  simp only [siteWidth,ScalarBounds.bits_eq_size]
  exact (((addressBits_rate hh).add (addressBits_rate hg)).add
    (addressBits_rate hp)).add (addressBits_rate hl)

theorem addressWidth_rate (hv : HasRate V 0) :
    HasRate (fun n l => addressWidth n (V n l)) 0 :=
  ((hv.add ((const_rate 14).add (scale_rate 6 (rank_rate.add constant_one)))).add
    (rank_rate.add hv)).add (const_rate 2)

theorem operandWidth_rate (ha : HasRate A 0) (hw : HasRate W 0) (hv : HasRate V 0) :
    HasRate (fun n l => operandWidth n (A n l) (W n l) (V n l)) 0 :=
  ((((readerWidth_rate hw).add ha).add (const_rate 4)).add (addressWidth_rate hv)).add
    (hv.add (const_rate 15))

theorem priceWidth_rate (ha : HasRate A 0) (hw : HasRate W 0) (hv : HasRate V 0) :
    HasRate (fun n l => priceWidth n (A n l) (W n l) (V n l)) 0 :=
  LayerPrice.expanded_rate (operandWidth_rate ha hw hv)

/-- The five terms of prefix_split, with the move widths at their actual
positions. The coefficient of the weight term is kept outside this lemma. -/
theorem prefix_parts_rate (hb : HasRate B 0) :
    HasRate (fun n l => prepare (B n l)) 0 ∧
    HasRate (fun n l => weights (B n l)) 0 ∧
    HasRate (fun n l => move 4 (B n l + raw (B n l))) 0 ∧
    HasRate (fun n l => chart (B n l)) 0 ∧
    HasRate (fun n l => move 2 (cursor (B n l))) 0 :=
  ⟨LayerPrice.prepare_rate hb,LayerPrice.weights_rate hb,
    LayerPrice.move_rate 4 (hb.add (LayerPrice.raw_rate hb)),LayerPrice.chart_rate hb,
    LayerPrice.move_rate 2 (LayerPrice.cursor_rate hb)⟩

theorem prefixUnit_rate (ha : HasRate A 0) (hw : HasRate W 0) (hv : HasRate V 0) :
    HasRate (fun n l => prefixUnit n (A n l) (W n l) (V n l)) 0 :=
  LayerPrice.R_rate (priceWidth_rate ha hw hv)

theorem switchWidth_rate (ha : HasRate A 0) (hw : HasRate W 0) (hv : HasRate V 0) :
    HasRate (fun n l => switchWidth n (A n l) (W n l) (V n l)) 0 :=
  (LayerPrice.cursor_rate (priceWidth_rate ha hw hv)).add (spaceWidth_rate hw)

/-- This direct scalar inequality is useful when one unit is required by
an outer controller. The separate cost formula retains the smaller rate
on the shared prefix. -/
theorem work_single (n d a w v U : ℕ) :
    work n d a w v U ≤ (rowLimit n d + listVolume n d a + 1) * (prefixUnit n a w v + U) := by
  rw [work,Nat.mul_add (rowLimit n d + listVolume n d a + 1)]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega))

theorem factor_rate (ha : HasRate A 0) (hw : HasRate W 0) (hv : HasRate V 0)
    (hu : HasRate U 0) :
    HasRate (fun n l => prefixUnit n (A n l) (W n l) (V n l) + U n l) 0 :=
  (prefixUnit_rate ha hw hv).add hu

theorem exponent_rate (red : Reduction d a s) : HasRate (fun n _ => a n) 0 :=
  rank_rate.mono (fun n _ => by have := red.cap n; omega)

theorem prefix_rate (red : Reduction d a s) (hw : HasRate W 0) (hv : HasRate V 0) :
    HasRate (fun n l => (rowLimit n (d n)+1)*prefixUnit n (a n) (W n l) (V n l)) (1-16*s) := by
  have one : HasRate (fun _ _ => 1) (1-16*s) :=
    red.rowLimit_rate.mono fun _ _ => ForestCost.rows_pos ..
  exact mul_zero_rate (red.rowLimit_rate.add one) (prefixUnit_rate (exponent_rate red) hw hv)

theorem work_rate (red : Reduction d a s) (hw : HasRate W 0) (hv : HasRate V 0)
    (hu : HasRate U 0) :
    HasRate (fun n l => work n (d n) (a n) (W n l) (V n l) (U n l)) (1-s) :=
  ((prefix_rate red hw hv).raise (show 1-16*s ≤ 1-s by linarith only [red.nonneg])).add
    (mul_zero_rate red.listVolume_rate hu)

theorem work_site_rate (red : Reduction d a s) (hw : HasRate W 0) (hu : HasRate U 0)
    (hh : HasRate H r) (hg : HasRate G t) (hp : HasRate P u) {z : ℝ} (hl : HasRate L z) :
    HasRate (fun n l => work n (d n) (a n) (W n l)
      (siteWidth (H n l) (G n l) (P n l) (L n l)) (U n l)) (1-s) :=
  work_rate red hw (siteWidth_rate hh hg hp hl) hu

theorem reserve_rate (red : Reduction d a s) (hb : HasRate B 0) :
    HasRate (fun n l => reserve n (d n) (a n) (B n l)) (1-s) := by
  have rows := red.rowLimit_rate.raise (show 1-16*s ≤ 1-s by linarith only [red.nonneg])
  exact mul_zero_rate ((rows.add red.listVolume_rate).add
    (constant_one.raise (sub_nonneg.mpr red.upper))) (TreeTailRate.arenaUnit_rate hb)

theorem before_rate (hr : 0 ≤ r) (hg : HasRate G r) :
    HasRate (fun n l => before n (G n l)) r := by
  have stack := ((const_rate 14).add (scale_rate 6 (rank_rate.add constant_one))).raise hr
  have aux := rank_rate.mul hg
  rw [zero_add] at aux
  exact stack.add aux

theorem allowance_rate (red : Reduction d a s) (hw : HasRate W 0) (hg : HasRate G (1-s)) :
    HasRate (fun n l => allowance n (d n) (a n) (W n l) (G n l)) (1-s) :=
  (before_rate (sub_nonneg.mpr red.upper) hg).add (reserve_rate red (spaceWidth_rate hw))

#print axioms readerWidth_rate
#print axioms spaceWidth_rate
#print axioms reserveFactor_rate
#print axioms siteWidth_rate
#print axioms addressWidth_rate
#print axioms operandWidth_rate
#print axioms priceWidth_rate
#print axioms prefix_parts_rate
#print axioms prefixUnit_rate
#print axioms switchWidth_rate
#print axioms work_single
#print axioms factor_rate
#print axioms exponent_rate
#print axioms prefix_rate
#print axioms work_rate
#print axioms work_site_rate
#print axioms reserve_rate
#print axioms before_rate
#print axioms allowance_rate

end CVPRelease.OrigMeter
