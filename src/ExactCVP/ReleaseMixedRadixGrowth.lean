import ExactCVP.ReleaseMixedRadixCenter

/-!
# Additive growth along every mixed-radix path

The recurrence uses the absolute value of a center. Clearing the row is
needed only when paying for rational intermediates, never to propagate
the suffix magnitude into the next step.
-/

namespace CVPRelease.MixedRadix

open Spec
open Tiny (center roundQ branches window Table leafCount)
open ScalarBounds (size_add size_sub_int)

variable {m n H Y k u r : ℕ} {A : Basis m n} {t : Fin m → ℚ} {g : Table m n}
    {z : Coeff n}

def increment (n H : ℕ) : ℕ := H + 2*n + 3

def pathBits (n H : ℕ) : ℕ := n * increment n H

def Bounded (z : Coeff n) (Y : ℕ) : Prop := ∀ j, (z j).natAbs.size ≤ Y

theorem Bounded.mono {V : ℕ} (h : Bounded z Y) (hv : Y ≤ V) : Bounded z V :=
  fun j => (h j).trans hv

theorem window_size (k : ℕ) : (window k).size = k/2 + 1 := by
  rw [window, Nat.pow_eq, Nat.size_pow]

theorem digit_size (hr : r < branches k) : r.size ≤ k/2 + 2 := by
  unfold branches at hr
  exact (Nat.size_le_size (show r ≤ 2*window k by omega)).trans
    (twice_size (window_size k).le)

/-- Magnitude only, with no bits charged for a common denominator. -/
theorem center_abs (hf : Fields A t g H) (i : Fin n)
    (hz : ∀ j, i < j → (z j).natAbs.size ≤ Y) :
    |center A t g i z| ≤ 2^(H+n+1) + n * ((2:ℚ)^Y * 2^(H+n+1)) := by
  have hp : (2:ℚ)^H ≤ 2^(H+n+1) := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [center_affine]
  refine (abs_sub ..).trans (add_le_add ((CenterBits.fits_abs (hf.target i)).trans hp)
    ((Finset.abs_sum_le_sum_abs _ _).trans ?_))
  calc
    _ ≤ ∑ _j : Fin n, (2:ℚ)^Y * 2^(H+n+1) := by
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : i < j
      · have h : |(z j : ℚ)| ≤ 2^Y := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs]
          exact_mod_cast (Nat.size_le.mp (hz j hj)).le
        rw [abs_mul]
        exact mul_le_mul h ((CenterBits.fits_abs (hf.matrix i j)).trans hp)
          (abs_nonneg _) (by positivity)
      · rw [row, ite_eq_right hj, Tiny.zeroQ_eq, mul_zero, abs_zero]
        positivity
    _ = _ := by simp

theorem offset_error (c : ℚ) (i : Fin n) (hr : r < branches i.val) :
    |((roundQ c + (r : ℤ) - window i.val : ℤ) : ℚ) - c| ≤ 2^(H+n+1) := by
  have h : |(r : ℚ) - window i.val| ≤ window i.val := by
    unfold branches at hr
    have hu : (r : ℚ) ≤ 2 * window i.val := by
      exact_mod_cast (show r ≤ 2 * window i.val by omega)
    exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℚ) r], by linarith⟩
  have hw : (window i.val : ℚ) ≤ 2^(H+n) := by
    rw [window, Nat.pow_eq, Nat.cast_pow, Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  rw [Tiny.roundQ_eq, Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_natCast,
    show (round c : ℚ) + r - window i.val - c =
      ((round c : ℚ)-c) + ((r : ℚ)-window i.val) by ring]
  apply (abs_add_le ..).trans
  rw [abs_sub_comm (round c : ℚ), pow_succ]
  linarith only [abs_sub_round c, h, hw, one_le_pow₀ (n := H+n) (by norm_num : (1:ℚ) ≤ 2)]

/-- One new integer costs the old suffix bound plus one increment. -/
theorem coordinate_size (hf : Fields A t g H) (i : Fin n)
    (hz : ∀ j, i < j → (z j).natAbs.size ≤ Y) (hr : r < branches i.val) :
    (roundQ (center A t g i z) + (r : ℤ) - window i.val).natAbs.size ≤ Y + increment n H := by
  have h := AffineGrowth.one (n := n) (one_le_pow₀ (by norm_num))
    (one_le_pow₀ (by norm_num)) (center_abs hf i hz) (offset_error _ i hr)
  have hn : (n : ℚ)+2 ≤ 2^(n+1) := by
    exact_mod_cast (show n+2 ≤ 2^(n+1) from Nat.lt_two_pow_self)
  have hb := h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn
    (by positivity)) (by positivity))
  rw [← pow_add, ← pow_add] at hb
  exact (CenterBits.size_of_abs hb).trans (by unfold increment; omega)

theorem round_size (hf : Fields A t g H) (i : Fin n)
    (hz : ∀ j, i < j → (z j).natAbs.size ≤ Y) :
    (roundQ (center A t g i z)).natAbs.size ≤ Y + increment n H := by
  have h := coordinate_size hf i hz (r := window i.val) (by unfold branches; omega)
  rwa [add_sub_cancel_right] at h

theorem write_bounded (hf : Fields A t g H) (i : Fin n)
    (hz : Bounded z Y) (hr : r < branches i.val) :
    Bounded (write A t g i z r) (Y + increment n H) := by
  intro j
  by_cases h : j = i
  · rw [h, write, Function.update_self]
    exact coordinate_size hf i (fun l _ => hz l) hr
  · rw [write, Function.update_of_ne h]
    exact (hz j).trans (Nat.le_add_right ..)

/-- Only the suffix at and beyond k needs to be small at entry. -/
theorem descend_bounded (hf : Fields A t g H) (hk : k ≤ n)
    (hz : ∀ j : Fin n, k ≤ j.val → (z j).natAbs.size ≤ Y) (hu : u < leafCount k) :
    Bounded (descend A t g k z u) (Y + k * increment n H) := by
  induction k generalizing z Y u with
  | zero =>
    rw [descend, Nat.zero_mul, Nat.add_zero]
    exact fun j => hz j (Nat.zero_le _)
  | succ k ih =>
    let i : Fin n := ⟨k,hk⟩
    obtain ⟨hd,hm,_⟩ := split_code hu
    rw [descend, dite_eq_left (show k < n from hk), Nat.succ_mul, ← Nat.add_assoc,
      Nat.add_right_comm]
    apply ih (by omega) _ hm
    intro j hj
    by_cases he : j = i
    · subst j
      rw [write, Function.update_self]
      exact coordinate_size hf i (fun l hl => hz l hl) hd
    · have ne : j.val ≠ k := fun e => he (Fin.ext e)
      rw [write, Function.update_of_ne he]
      exact (hz j (by omega)).trans (Nat.le_add_right ..)

theorem decode_bounded (hf : Fields A t g H) (hu : u < leafCount n) :
    Bounded (decode A t g u) (pathBits n H) := by
  unfold decode pathBits
  simpa only [Nat.zero_add] using
    descend_bounded hf le_rfl (z := fun _ => 0) (Y := 0) (by simp) hu

theorem explore_bounded (hf : Fields A t g H)
    (hz : z ∈ (Tiny.explore A t g n (fun _ => 0)).leaves) :
    Bounded z (pathBits n H) := by
  rw [← leaves_eq, mem_leaves] at hz
  obtain ⟨u,hu,rfl⟩ := hz
  exact decode_bounded hf hu

#print axioms increment
#print axioms pathBits
#print axioms Bounded.mono
#print axioms window_size
#print axioms digit_size
#print axioms offset_error
#print axioms round_size
#print axioms write_bounded
#print axioms decode_bounded
#print axioms center_abs
#print axioms coordinate_size
#print axioms descend_bounded
#print axioms explore_bounded

end CVPRelease.MixedRadix
