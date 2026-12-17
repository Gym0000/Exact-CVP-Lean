import ExactCVP.ReleaseHeaderFeeBounds

/-!
# Substituting uniform widths

The two arguments of each cost remain the original rank and input length.
One bound works simultaneously for every instance with those indices.
-/

namespace CVPRelease.HeaderFee

open CVP.Parameters (Cost HasRate constant_one)
open LinkRate (const_rate scale_rate mul_zero_rate)
open LinftySVP.Algorithm (Memory)
open ListHeaders (Args View Variant)

variable {W B C : Cost}

/-- A uniform rate-zero dimension and width bound suffices for every header. -/
theorem Head_rate (hw : HasRate W 0) :
    HasRate (fun N L => Head (W N L)) 0 := by
  have addr := hw.add (const_rate 5)
  have width := (scale_rate 18 hw).add (const_rate 8)
  exact mul_zero_rate ((constant_one.add (scale_rate 3 addr)).add
    (SvcRate.pow_rate width 2)) (const_rate 24)

/-- The additional charge for the four frame blocks has rate zero. -/
theorem Over_rate (hw : HasRate W 0) :
    HasRate (fun N L => Over (W N L)) 0 := by
  have width := (scale_rate 2 hw).add (const_rate 3)
  exact mul_zero_rate ((constant_one.add (scale_rate 3 hw)).add
    (SvcRate.pow_rate width 2)) (const_rate 185)

/-- Each endpoint is paid once at the original indices. -/
theorem endpoints_rate (hw : HasRate W 0) (hb : HasRate B 0) (hc : HasRate C 0) :
    HasRate (fun N L => B N L + C N L + Over (W N L)) 0 :=
  (hb.add hc).add (Over_rate hw)

/-- The chosen images, dimensions, descriptors and placement can all vary
independently with the two size indices. -/
theorem price_rate {v : ℕ → ℕ → Variant} {m n pc : Cost}
    {a : ℕ → ℕ → Args} {d : ℕ → ℕ → View} (hw : HasRate W 0)
    (h : ∀ N L, Sizes (W N L) (m N L) (n N L) (a N L) (d N L) (pc N L)) :
    HasRate (fun N L => ListHeaders.price (v N L) (m N L) (n N L)
      (a N L) (d N L) (pc N L)) 0 :=
  (Head_rate hw).mono fun N L => price_le _ (h N L)

/-- The actual frame bill has rate zero. Only the width of the ceiling
is bounded, with no growth hypothesis on its numerical value. -/
theorem total_rate {H : Cost} {s : ℕ → ℕ → Memory}
    (hw : HasRate W 0) (hb : HasRate B 0) (hc : HasRate C 0)
    (words : ∀ N L, HotFrames.Words (W N L) (s N L))
    (height : ∀ N L, (H N L).size ≤ W N L) :
    HasRate (fun N L => HotFrames.total (H N L)
      (HotFrames.wordBound (H N L) (s N L)) (B N L) (C N L)) 0 :=
  (endpoints_rate hw hb hc).mono fun N L => total_le (words N L) (height N L) _ _

/-- Choose both budgets before any variant, memory, placement or call costs.
This also covers multiple unrelated histories at the same pair of indices. -/
theorem uniform (hw : HasRate W 0) (hb : HasRate B 0) (hc : HasRate C 0) :
    HasRate (fun N L => Head (W N L)) 0 ∧
    HasRate (fun N L => B N L + C N L + Over (W N L)) 0 ∧
    (∀ N L v m n a d pc, Sizes (W N L) m n a d pc →
      ListHeaders.price v m n a d pc ≤ Head (W N L)) ∧
    ∀ N L (s : Memory) (H b c : ℕ), HotFrames.Words (W N L) s →
      H.size ≤ W N L → b ≤ B N L → c ≤ C N L →
      HotFrames.total H (HotFrames.wordBound H s) b c ≤ B N L + C N L + Over (W N L) := by
  refine ⟨Head_rate hw, endpoints_rate hw hb hc, fun _ _ v _ _ _ _ _ h => price_le v h, ?_⟩
  intro N L s H b c words height left right
  exact (total_le words height b c).trans (Nat.add_le_add_right (Nat.add_le_add left right) _)

#print axioms Head_rate
#print axioms Over_rate
#print axioms endpoints_rate
#print axioms price_rate
#print axioms total_rate
#print axioms uniform

end CVPRelease.HeaderFee
