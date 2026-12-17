import ExactCVP.ReleasePivotCore

/-!
# Size of the actual C5 call

Neither reversing nor dropping trailing zeroes loses any magnitude bits.
The only saving in `zwidth` is one per omitted zero coordinate.
-/

namespace CVPRelease.Pivot

open LinftySVP.Layered.Main GS
open LinftySVP.Layered.Main.Impl.ReduceBasis.Completion
  (magnitude entryMagnitude requiredWidth stepBound stepBound_le_fee)

variable {n : ℕ} (z : Fin n → ℤ)

theorem sum_size_input :
    (∑ i, (input z i).natAbs.size) = ∑ i, (z i).natAbs.size := by
  let e : Fin (active z) → Fin n := fun i => Fin.castLE (active_le z) (oldOrder i)
  have inj : Function.Injective e := by
    intro i j h
    exact oldOrder.injective (Fin.ext (congrArg (@Fin.val n) h))
  refine Fintype.sum_of_injective e inj _ _ ?_ ?_
  · intro i hi
    have tail : active z ≤ i.val := by
      by_contra! h
      refine hi ⟨oldOrder (⟨i.val,h⟩ : Fin (active z)), ?_⟩
      unfold e
      rw [oldOrder_oldOrder]
      rfl
    rw [zero_of_active_le z i tail]
    rfl
  · intro i
    rw [input_apply]

theorem zwidth_input_exact :
    C5.zwidth (input z) + (n - active z) = C5.zwidth z := by
  simp only [C5.zwidth, Finset.sum_add_distrib, sum_size_input, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have := active_le z
  omega

theorem zwidth_input_le : C5.zwidth (input z) ≤ C5.zwidth z :=
  (Nat.le_add_right _ _).trans (zwidth_input_exact z).le

theorem magnitude_input : magnitude (input z) = magnitude z := by
  apply le_antisymm
  · refine max_le (le_max_left ..) (Finset.sup_le fun i _ => ?_)
    rw [input_apply]
    exact entryMagnitude z _
  · refine max_le (le_max_left ..) (Finset.sup_le fun i _ => ?_)
    by_cases hi : i.val < active z
    · have h := entryMagnitude (input z) (oldOrder (⟨i.val,hi⟩ : Fin (active z)))
      rw [input_oldOrder] at h
      exact h
    · rw [zero_of_active_le z i (le_of_not_gt hi)]
      exact Nat.zero_le _

theorem width_input_le :
    requiredWidth (active z) (magnitude (input z)) ≤ requiredWidth n (magnitude z) := by
  rw [magnitude_input]
  unfold requiredWidth
  have := Nat.mul_le_mul_right ((magnitude z).size + 1) (active_le z)
  omega

theorem stepBound_input_le :
    stepBound (active z) (magnitude (input z)).size ≤ C5.arithmeticFee (C5.zwidth z) := by
  apply (stepBound_le_fee (input z)).trans
  unfold C5.arithmeticFee
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (zwidth_input_le z) _) _)

#print axioms sum_size_input
#print axioms zwidth_input_exact
#print axioms magnitude_input
#print axioms width_input_le
#print axioms stepBound_input_le

end CVPRelease.Pivot
