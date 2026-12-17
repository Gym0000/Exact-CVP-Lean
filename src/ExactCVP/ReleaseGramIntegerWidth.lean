import ExactCVP.ReleaseGramIntegerReadout

/-!
# Uniform widths for the integer table

The input bound counts binary magnitude digits. At scale one the bordered
determinant bound needs no allowance for clearing rational denominators.
It applies to frozen columns at their own cuts, and also to partial dot
products by zeroing any subset of the original input coordinates.
-/

namespace CVPRelease.GramInteger

open GramCore CVPBase ProjectionBits RationalChart
open scoped Matrix

/-- A single magnitude budget at every prefix, with one bit for strictness. -/
def storeBits (m n B : ℕ) : ℕ := detBits (n + 1) (m + (B + B)) + 1

/-- Both products and the subtraction in a blend fit in twice the storage width. -/
def workBits (m n B : ℕ) : ℕ := storeBits m n B + storeBits m n B

theorem storeBits_eq (m n B : ℕ) :
    storeBits m n B = (n + 1) ^ 2 + (n + 1) * (m + 2 * B) + 1 := by
  unfold storeBits detBits
  ring

theorem workBits_le (m n B : ℕ) : workBits m n B ≤ 2 * (m + n + B + 2) ^ 2 := by
  rw [workBits, storeBits_eq]
  ring_nf
  omega

variable {m n B k b : ℕ} {A : Data m n} {t x y : Column m} {s : Table m n}
  {hk : k ≤ n} {z : ℤ}

theorem cleared_int_iff : Cleared 1 b (z : ℚ) ↔ z.natAbs ≤ 2 ^ b := by
  simp only [Cleared, Exact.mul_eq, one_mul, Rat.den_intCast, Rat.num_intCast, true_and]
  rfl

theorem size_of_cleared (h : Cleared 1 b (z : ℚ)) : z.natAbs.size ≤ b + 1 :=
  Nat.size_le.mpr ((cleared_int_iff.mp h).trans_lt
    (pow_lt_pow_right₀ (by decide) (Nat.lt_succ_self _)))

theorem cleared_input (hx : ∀ r, (x r).natAbs.size ≤ B) (r : Fin m) :
    Cleared 1 B (GramCore.cast x r) := by
  rw [← cast_apply, cleared_int_iff]
  exact (Nat.size_le.mp (hx r)).le

theorem cleared_prefix (ha : ∀ j r, (A j r).natAbs.size ≤ B) (hk : k ≤ n)
    (r : Fin m) (j : Fin k) :
    Cleared 1 B (prefixMatrix (basis A) k hk r j) :=
  cleared_input (ha (j.castLE hk)) r

private theorem cleared_one (b : ℕ) : Cleared 1 b 1 := by
  simpa only [Int.cast_one] using (cleared_int_iff (z := 1) (b := b)).mpr
    (show 1 ≤ (2 : ℕ) ^ b from Nat.pow_pos (by decide))

/-- Apply the common bound directly to the mixed integer determinant. -/
theorem cleared_border (ha : ∀ j r, (A j r).natAbs.size ≤ B) (hk : k ≤ n)
    {u : Column m} (hu : ∀ r, Cleared 1 B (GramCore.cast u r))
    (hx : ∀ r, (x r).natAbs.size ≤ B) :
    Cleared 1 (detBits (n + 1) (m + (B + B))) ((border A hk u x).det : ℚ) := by
  rw [cast_border_det]
  have h := cleared_borderedGram (cleared_prefix ha hk) hu (cleared_input hx)
  rw [one_mul, one_pow] at h
  exact h.mono (detBits_mono (Nat.succ_le_succ hk) le_rfl)

theorem Correct.denom_size (h : Correct A t hk s) (ha : ∀ j r, (A j r).natAbs.size ≤ B) :
    s.denom.natAbs.size ≤ storeBits m n B := by
  apply size_of_cleared
  rw [h.denom, prefixGramDet]
  have hc := cleared_gram (cleared_prefix ha hk) (cleared_one B)
  rw [one_mul, one_pow] at hc
  exact hc.mono (detBits_mono (Nat.succ_le_succ hk) le_rfl)

theorem Scaled.size (hy : Scaled A hk x y) (hA : LinearIndependent ℚ (basis A).col)
    (ha : ∀ j r, (A j r).natAbs.size ≤ B) (hx : ∀ r, (x r).natAbs.size ≤ B) (r : Fin m) :
    (y r).natAbs.size ≤ storeBits m n B := by
  rw [hy.minor hA r]
  apply size_of_cleared
  refine cleared_border ha hk (fun a => ?_) hx
  rw [← cast_apply, cleared_int_iff]
  by_cases h : a = r
  · simp only [h, Pi.single_eq_same, Int.natAbs_one]
    exact Nat.pow_pos (by decide)
  · simp only [Pi.single_eq_of_ne h, Int.natAbs_zero, Nat.zero_le]

theorem Scaled.dot_size (hy : Scaled A hk x y) (hA : LinearIndependent ℚ (basis A).col)
    (ha : ∀ j r, (A j r).natAbs.size ≤ B) (hx : ∀ r, (x r).natAbs.size ≤ B)
    {u : Column m} (hu : ∀ r, (u r).natAbs.size ≤ B) :
    (dot y u).natAbs.size ≤ storeBits m n B := by
  rw [hy.dot_minor hA]
  exact size_of_cleared (cleared_border ha hk (cleared_input hu) hx)

/-- The same estimate holds for every partial sum, in any order without
repeated indices, including the empty sum and each single product. -/
theorem Scaled.partial_size (hy : Scaled A hk x y) (hA : LinearIndependent ℚ (basis A).col)
    (ha : ∀ j r, (A j r).natAbs.size ≤ B) (hx : ∀ r, (x r).natAbs.size ≤ B)
    {u : Column m} (hu : ∀ r, (u r).natAbs.size ≤ B) (S : Finset (Fin m)) :
    (∑ r ∈ S, y r * u r).natAbs.size ≤ storeBits m n B := by
  let w : Column m := fun r => if r ∈ S then u r else 0
  have hw (r : Fin m) : (w r).natAbs.size ≤ B := by
    by_cases hr : r ∈ S
    · simpa only [w, ite_eq_left hr] using hu r
    · simp [w, hr]
  have he : dot y w = ∑ r ∈ S, y r * u r := by
    simp only [dot_eq, w, mul_ite, mul_zero, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [← he]
  exact hy.dot_size hA ha hx hw

/-- All entries and all input pairings of a table use the same magnitude budget. -/
structure Bounded (B w : ℕ) (s : Table m n) : Prop where
  denom : s.denom.natAbs.size ≤ w
  cols : ∀ j r, (s.cols j r).natAbs.size ≤ w
  target : ∀ r, (s.target r).natAbs.size ≤ w
  pairing : ∀ j (x : Column m), (∀ r, (x r).natAbs.size ≤ B) →
    (dot (s.cols j) x).natAbs.size ≤ w
  partialSum : ∀ j (x : Column m), (∀ r, (x r).natAbs.size ≤ B) → ∀ S : Finset (Fin m),
    (∑ r ∈ S, s.cols j r * x r).natAbs.size ≤ w

/-- Frozen entries use the cut of their own pivot. -/
theorem Correct.col_cut (h : Correct A t hk s) (j : Fin n) :
    ∃ l, ∃ hl : l ≤ n, Scaled A hl (A j) (s.cols j) := by
  rcases lt_or_ge j.val k with hj | hj
  · exact ⟨j.val, j.isLt.le, h.frozen j hj⟩
  · exact ⟨k, hk, h.cols j hj⟩

theorem Correct.bounded (h : Correct A t hk s) (hA : LinearIndependent ℚ (basis A).col)
    (ha : ∀ j r, (A j r).natAbs.size ≤ B) (ht : ∀ r, (t r).natAbs.size ≤ B) :
    Bounded B (storeBits m n B) s := by
  refine ⟨h.denom_size ha, ?_, h.target.size hA ha ht, ?_, ?_⟩
  · intro j
    obtain ⟨_, _, hj⟩ := h.col_cut j
    exact hj.size hA ha (ha j)
  · intro j x hx
    obtain ⟨_, _, hj⟩ := h.col_cut j
    exact hj.dot_size hA ha (ha j) hx
  · intro j x hx
    obtain ⟨_, _, hj⟩ := h.col_cut j
    exact hj.partial_size hA ha (ha j) hx

/-- Uniform even for calls after the final cut. -/
theorem run_bounded (hA : LinearIndependent ℚ (basis A).col)
    (ha : ∀ j r, (A j r).natAbs.size ≤ B) (ht : ∀ r, (t r).natAbs.size ≤ B) (k : ℕ) :
    Bounded B (storeBits m n B) (run A t k) := by
  rcases le_total k n with hk | hk
  · exact (run_correct hA t hk).bounded hA ha ht
  · rw [run_stable A t hk]
    exact (run_correct hA t le_rfl).bounded hA ha ht

#print axioms cleared_one

end CVPRelease.GramInteger
