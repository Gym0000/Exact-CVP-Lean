import ExactCVP.ReleaseWeakBall
import ExactCVP.ReleaseCoverProb
import ExactCVP.ReleaseGrid

/-!
# Counting the centers of a movement net

The closed energy sublevel is finite. At a farthest center it is exactly
a closed norm ball in lattice coordinates. If the radius is zero, only
the distinguished zero move is needed.
-/

namespace CVPRelease.Moves

open CVP CVP.FixedMoves CVP.ListCard CVP.NetMass

variable {m n d u : ℕ} (A : Spec.Basis m n) {s : ℝ}

/-- An entire one-fifth neighborhood fits inside the common dyadic cutoff.
This applies to any hit, including equality on either boundary. -/
theorem hit_bound (hs : 0 < s) (hn : 132*d ≤ n) (room : 4*n*s ≤ (2:ℝ)^u)
    {z w : Ambient m} (hz : Q s z ≤ 8*d) (hw : ‖z - w‖ ≤ ‖z‖/5) :
    ‖w‖ ≤ (2:ℝ)^u := by
  rw [norm_sub_rev] at hw
  exact (length_bound hs hn (by linarith only [hz, Nat.cast_nonneg (α := ℝ) d] :
    Q s z ≤ 32*d) hw).trans room

/-- When the zero vector is the only possible center, even an empty
sample works. The zero at the head is supplied by `NetDepth.Covered`. -/
theorem covered_of_only_zero {q : ℚ}
    (hz : ∀ z ∈ centers (groupOf A) (Real.sqrt (q:ℝ)) d, (z : Ambient m) = 0)
    (xs : List (Spec.Coeff n)) : NetDepth.Covered A d q xs := by
  intro v hv small
  have eq : v = 0 := hz ⟨v, hv⟩ small
  exact ⟨0, List.mem_cons_self, by simp [eq, Rect.point_zero]⟩

/-- The public exponent for the weak sampler also pays for the union over
all centers. No coefficient-count or minimum-distance hypothesis is needed. -/
theorem centers_le (hA : LinearIndependent ℚ A.col)
    (hs : 0 < s) (hn : 132*d ≤ n) (room : 4*n*s ≤ (2:ℝ)^u) :
    (centers (groupOf A) s d).ncard ≤ 2 ^ Weak.height A u := by
  let C := centers (groupOf A) s d
  have fin : C.Finite := centers_finite _ hs _
  have zero : (0 : groupOf A) ∈ C := by
    change Q s (0 : Ambient m) ≤ 8*d
    simp [Q]
  obtain ⟨z, hz, far⟩ := fin.toFinset.exists_max_image (fun x => ‖(x : Ambient m)‖)
    ⟨0, fin.mem_toFinset.mpr zero⟩
  have farthest (x : groupOf A) (hx : x ∈ C) : ‖(x:Ambient m)‖ ≤ ‖(z:Ambient m)‖ :=
    far x (fin.mem_toFinset.mpr hx)
  by_cases h0 : (z : Ambient m) = 0
  · have sub : C ⊆ {0} := by
      intro x hx
      have le := farthest x hx
      rw [h0, norm_zero, norm_le_zero_iff] at le
      exact Subtype.ext le
    refine (Set.ncard_le_ncard sub (Set.finite_singleton _)).trans ?_
    rw [Set.ncard_singleton]
    exact Nat.two_pow_pos _
  have small : Q s (z:Ambient m) ≤ 8*d := fin.mem_toFinset.mp hz
  have hu : ‖(z:Ambient m)‖ ≤ (2:ℝ)^u :=
    hit_bound hs hn room small (by rw [sub_self, norm_zero]; positivity)
  obtain ⟨b, hb⟩ := Grid.matrix_coords A hA
  have coords (x : groupOf A) : point A (b x) = (x:Ambient m) := by
    rw [← hb, b.symm_apply_apply]
  have image : b '' C = {c | ‖point A c‖ ≤ ‖(z:Ambient m)‖} := by
    ext c
    constructor
    · rintro ⟨x, hx, rfl⟩
      change ‖point A (b x)‖ ≤ _
      rw [coords]
      exact farthest x hx
    · intro hc
      refine ⟨b.symm c, ?_, b.apply_symm_apply c⟩
      change Q s (b.symm c : Ambient m) ≤ 8*d
      rw [hb]
      refine le_trans ?_ small
      unfold Q
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hc 2) (zero_le_one.trans kappa_ge)) (sq_nonneg _)
  change C.ncard ≤ _
  rw [← Set.ncard_image_of_injective C b.injective, image]
  exact Rect.ball_count A hA u z.property h0 hu

end CVPRelease.Moves
