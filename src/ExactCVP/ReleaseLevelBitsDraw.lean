import ExactCVP.ReleaseLevelBitsFields

/-!
# Pointwise growth under the two reverse readers

The shared suffix table uses `Reverse.program`. The integer series
implementation in `CenterBits` uses `IntegerReverse.program`. We keep
the two outputs distinct. Both obey the same window condition, including
the mode returned on exhaustion.
-/

namespace CVPRelease.LevelBits

open CVP.BinaryFiber CVPBase RationalChart GDD.Sampling
open CenterBits (Fields outputGrowth centerGrowth dotGrowth)
open ScalarBounds (ratBits)
open Reverse (State before tapeBits)

variable {p n d m k h Y s J w : ℕ} {B : Spec.Basis p (15*d+m)} {t : Fin p → ℚ}
    {M : Maps (15*d) m} {hk : k ≤ 15*d+m} {y : Fin (15*d+m-k) → ℤ}
    {q : Fin k → ℚ} {z : State k}

/-- The bit increment in the original integer coordinates, including
the last multiplication by the integer shear. -/
def liftGrowth (n h J s : ℕ) : ℕ := outputGrowth n h s + J + n + 1

/-- After concatenation the shear multiplies magnitudes by at most
`n * 2^J`. The suffix width appears once in the result. -/
theorem lift_size (M : Maps (15*d) m) (J : ℕ)
    (hz : ∀ i, (z i).natAbs.size ≤ Y + outputGrowth (15*d+m) h s)
    (hy : ∀ j, (y j).natAbs.size ≤ Y) (j : Fin (15*d+m)) :
    (Shear.applyT M J (ChartBasis.concat (15*d+m) z y) j).natAbs.size ≤
      Y + liftGrowth (15*d+m) h J s := by
  have hc := CenterBits.concat_size hz (fun l => (hy l).trans (Nat.le_add_right _ _))
  have hu := RowGrowth.lifted M (CenterBits.covered_of_size hc) J
  simpa only [liftGrowth, Nat.add_assoc] using RowGrowth.size_of_covered hu j

private theorem factor_le (n h s : ℕ) :
    ((n : ℚ) + 2) * 2 ^ (h + s + 3) ≤ 2 ^ (n + h + s + 4) := by
  have hn : (n : ℚ) + 2 ≤ 2 ^ (n + 1) := by
    exact_mod_cast (show n + 2 ≤ 2 ^ (n + 1) from Nat.lt_two_pow_self)
  rw [show n + h + s + 4 = n + 1 + (h + s + 3) by omega, pow_add _ (n + 1)]
  exact mul_le_mul_of_nonneg_right hn (by positivity)

section Path

variable (hf : Fields (levelMatrix B M J) hk t q h)
    (hy : ∀ j, (y j).natAbs.size ≤ Y) (hs : 1 ≤ s)

include hf hy hs in
/-- A deterministic bound for any legal sequence of window choices.
Reverse induction propagates just the magnitudes of the integers. -/
theorem window_output_size
    (hw : ∀ i, z i ∈ scalarWindow (.shifted (levelCenter B M J hk t y i (before i z)))
      (scalarCeilWidth (q i)) (scalarBudgetT (1 / 2 ^ s))) (i : Fin k) :
    (z i).natAbs.size ≤ Y + outputGrowth (15*d+m) h s := by
  let n := 15*d+m
  let L := (2 : ℚ) ^ (h + s + 3)
  let F := (2 : ℚ) ^ (n + h + s + 4)
  have hL : 1 ≤ L := one_le_pow₀ (by norm_num)
  have hF : 1 ≤ F := one_le_pow₀ (by norm_num)
  have hY : (1 : ℚ) ≤ 2 ^ Y := one_le_pow₀ (by norm_num)
  have small {a : ℚ} (ha : Spine.Fits h a) : |a| ≤ L :=
    (CenterBits.fits_abs ha).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have step (l : Fin k) (R : ℚ) (hle : 2 ^ Y ≤ R)
      (hv : AffineGrowth.Covered (before l z) R) : |(z l : ℚ)| ≤ R * F := by
    have hR := hY.trans hle
    have old := AffineGrowth.concatenate hv
      (fun j => (CenterBits.covered_of_size hy j).trans hle)
    have hsum := AffineGrowth.later (levelMatrix B M J) (l.castLE hk) _ hL hR
      (fun j hj => small (hf.coefficient l j hj)) old
    let a := levelCenter B M J hk t y l (before l z)
    have herr : |(z l : ℚ) - a| ≤ L := by
      have edge := ((mem_scalarWindow_iff ..).mp (hw l)).2
      change |(z l : ℝ) - (a : ℝ)| ≤ _ at edge
      refine le_trans ?_ (CenterBits.scalar_window (hf.positive l) (hf.width l) hs).2.2
      exact_mod_cast edge
    refine le_trans (AffineGrowth.one (n := n) hL hR ?_ herr)
      (mul_le_mul_of_nonneg_left (factor_le n h s) (zero_le_one.trans hR))
    unfold a
    rw [levelCenter_later]
    exact (abs_sub ..).trans (add_le_add (small (hf.coordinate l)) hsum)
  have hz := AffineGrowth.reverse_bound hF hY step i
  rw [outputGrowth, ← Nat.add_assoc]
  apply CenterBits.size_of_abs
  refine hz.trans ?_
  rw [pow_add _ Y, Nat.mul_comm (15*d+m) (15*d+m+h+s+4), pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hF hk) (by positivity)

include hf hy in
/-- A single application of the cleared affine row suffices after the
integer output is bounded. No denominator depends on the incoming width. -/
theorem center_of_output (hz : ∀ i, (z i).natAbs.size ≤ Y + outputGrowth (15*d+m) h s)
    (i : Fin k) :
    ratBits (levelCenter B M J hk t y i (before i z)) ≤ Y + centerGrowth (15*d+m) h s := by
  have hv (j : Fin k) : (before i z j).natAbs.size ≤ Y + outputGrowth (15*d+m) h s := by
    rw [before]
    split
    · exact hz j
    · simp
  rw [CenterBits.levelCenter_dot, CenterBits.centerGrowth, ← Nat.add_assoc]
  exact (CenterBits.dot_bounds (hf.coordinate i) (hf.row i)
    (CenterBits.concat_size hv fun j => (hy j).trans (Nat.le_add_right _ _))).ratBits_le

end Path

/-- Pointwise conclusions at a specified output. The series certificate
bounds the integer coin for every legal proposal at these centers,
whether or not that coin was used to produce the output. -/
structure DrawBounds (M : Maps (15*d) m) (J : ℕ) (q : Fin k → ℚ)
    (c : Fin k → State k → ℚ) (y : Fin (15*d+m-k) → ℤ) (z : State k) (h Y s : ℕ) : Prop where
  output : ∀ i, (z i).natAbs.size ≤ Y + outputGrowth (15*d+m) h s
  center : ∀ i, ratBits (c i (before i z)) ≤ Y + centerGrowth (15*d+m) h s
  window : ∀ i, IntegerReverse.WindowBounds (q i) (c i (before i z))
    (Y + centerGrowth (15*d+m) h s) s
  coin : ∀ i, IntegerReverse.CoinBounds (q i) (c i (before i z))
    (Y + centerGrowth (15*d+m) h s) s (z i)
  lifted : ∀ j, (Shear.applyT M J (ChartBasis.concat (15*d+m) z y) j).natAbs.size ≤
    Y + liftGrowth (15*d+m) h J s

/-- The rounded sampler used in the shared reader, on any sufficient
reservation, including a reservation smaller than the field budget. -/
theorem reverse_of_fields (hf : Fields (levelMatrix B M J) hk t q h)
    (hy : ∀ j, (y j).natAbs.size ≤ Y) (hs : 1 ≤ s) (hw : ∀ i, ratBits (q i) ≤ w)
    (x : Scalar.Tape (tapeBits k w s)) :
    let c := levelCenter B M J hk t y
    DrawBounds M J q c y (Reverse.program w s q c x) h Y s := by
  intro c
  let z := Reverse.program w s q c x
  have hwin (i : Fin k) := (Reverse.program_path hf.positive hw hs c x i).window
  have hz := window_output_size hf hy hs (z := z) hwin
  have hc := center_of_output hf hy hz
  have hb (i : Fin k) : IntegerReverse.WindowBounds (q i) (c i (before i z))
      (Y + centerGrowth (15*d+m) h s) s := by
    have bound := ScalarBounds.shifted_bounds (hf.positive i)
      ((hf.reservation i).trans (CenterBits.field_le_center ..)) (hc i) hs
    exact ⟨bound, fun l hl => IntegerReverse.coin_bounds (hf.positive i) hs (bound.candidate l hl)⟩
  exact ⟨hz, hc, hb, fun i => (hb i).series _ (hwin i), lift_size M J hz hy⟩

/-- An integer series draw at the shared reader's exact width. Use the
equality of the scans to transport the whole dependent tape statement. -/
theorem integer_of_fields {Q : ℚ}
    (hf : Fields (levelMatrix B M J) hk t (levelWidthSq B M J hk Q) h)
    (hy : ∀ j, (y j).natAbs.size ≤ Y) (hs : 1 ≤ s) :
    let w := RationalReader.width B hk J Q
    let q := levelWidthSq B M J hk Q
    let c := levelCenter B M J hk t y
    ∀ x : Scalar.Tape (tapeBits k w s),
      DrawBounds M J q c y (IntegerReverse.program w s q c x) h Y s := by
  rw [width_eq B M J hk Q]
  intro w q c x
  have hb := (CenterBits.computed_bounds hf hy hs).2 x
  have hz := fun i => (hb i).1
  have hw : ∀ i, ratBits (q i) ≤ w := le_widthBits _ hk Q
  refine ⟨hz, fun i => (hb i).2.1, ?_, fun i => (hb i).2.2, lift_size M J hz hy⟩
  intro i
  exact CenterBits.reachable_window hf hy hs
    ((IntegerReverse.reachable_iff hf.positive hw hs c i _).mpr ⟨x, rfl⟩)

end CVPRelease.LevelBits
