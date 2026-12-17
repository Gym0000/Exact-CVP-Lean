import ExactCVP.ReleaseSpineTrace

/-!
# Bit growth along the rational spine

The search and variance update only rescale one rational at a time or
select the larger of two rationals. Reduction by a gcd never increases
either component. We bound numerator magnitude and denominator separately,
including the intermediate window squares at all candidate indices.
-/

namespace CVPRelease.Spine

open CVP.Parameters Pick

/-- Both unsigned components use at most `b` binary digits. -/
def Fits (b : ℕ) (x : ℚ) : Prop :=
  x.num.natAbs < Nat.pow 2 b ∧ x.den < Nat.pow 2 b

/-- An upper bound on the increase in bits per variance update. -/
def growth (n : ℕ) : ℕ := ell n * (24 * count n + 4) + 4

theorem growth_eq (n : ℕ) : growth n = 24 * ell n ^ 4 + 4 * ell n + 4 := by
  rw [growth, count_eq]
  ring

variable {b c d n i : ℕ} {x y : ℚ}

theorem Fits.size (h : Fits b x) : x.num.natAbs.size ≤ b ∧ x.den.size ≤ b :=
  ⟨Nat.size_le.mpr h.1, Nat.size_le.mpr h.2⟩

theorem Fits.mono (h : Fits b x) (hle : b ≤ c) : Fits c x :=
  ⟨h.1.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hle),
    h.2.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hle)⟩

private theorem fraction_fits {a d : ℕ} (ha : a < 2 ^ b) (hd : d < 2 ^ b)
    (hb : 1 < 2 ^ b) : Fits b (fraction a d) := by
  dsimp only [fraction]
  split
  · exact ⟨Nat.zero_lt_one.trans hb, hb⟩
  split
  · exact ⟨(Nat.div_le_self _ _).trans_lt ha, (Nat.div_le_self _ _).trans_lt hd⟩
  · exact ⟨Nat.zero_lt_one.trans hb, hb⟩

/-- Bounding the two integer multipliers suffices even before cancellation. -/
theorem Fits.rescale {a : ℕ} (hx : Fits b x) (ha : a ≤ 2 ^ c) (hd : d ≤ 2 ^ c) :
    Fits (b + c) (Pick.rescale x a d) := by
  have hu : x.num.toNat < 2 ^ b := (Int.toNat_le.mpr Int.le_natAbs).trans_lt hx.1
  apply fraction_fits
  · rw [Nat.pow_add]
    exact Nat.mul_lt_mul_of_lt_of_le hu ha (by positivity)
  · rw [Nat.pow_add]
    exact Nat.mul_lt_mul_of_lt_of_le hx.2 hd (by positivity)
  · exact (show 1 ≤ x.den from x.den_pos).trans_lt hx.2
      |>.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right b c))

private theorem multipliers (hi : i ≤ count n) :
    Nat.pow (N n) (24 * i) * Nat.pow (N n) 4 ≤ 2 ^ growth n ∧
    Nat.pow (N n) 8 ≤ 2 ^ growth n ∧ 16 * n * n ≤ 2 ^ growth n := by
  have hN : n ≤ 2 ^ ell n := by
    rw [← N_eq]
    exact (by omega : n ≤ 2 * n).trans (two_mul_le_N n)
  have hpow : 2 ^ (ell n * (24 * i + 4)) ≤ (2 : ℕ) ^ growth n := by
    apply Nat.pow_le_pow_right (by decide)
    unfold growth
    exact (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)).trans
      (Nat.le_add_right _ _)
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.pow_mul, Nat.pow_add] at hpow
    exact hpow
  · change (2 ^ ell n) ^ 8 ≤ (2 : ℕ) ^ growth n
    rw [← Nat.pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    by_cases hn : 0 < n
    · have hc := count_pos hn
      exact (Nat.mul_le_mul_left (ell n) (by omega : 8 ≤ 24 * count n + 4)).trans
        (Nat.le_add_right _ _)
    · have hz : ell n = 0 := Nat.eq_zero_of_not_pos (mt (ell_pos_iff n).mp hn)
      rw [hz, Nat.zero_mul]
      exact Nat.zero_le _
  · calc
      16 * n * n ≤ 2 ^ 4 * 2 ^ ell n * 2 ^ ell n :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hN) hN
      _ ≤ 2 ^ growth n := by
        rw [← Nat.pow_add, ← Nat.pow_add]
        apply Nat.pow_le_pow_right (by decide)
        have := Nat.mul_le_mul_left (ell n) (by omega : 2 ≤ 24 * count n + 4)
        unfold growth
        omega

/-- Every candidate can be evaluated within one increment of the incoming
width, including indices other than the minimizer. -/
theorem Fits.windows (hx : Fits b x) (hi : i ≤ count n) :
    Fits (b + growth n) (qSq x n i) ∧ Fits (b + growth n) (rSq x n i) ∧
      Fits (b + growth n) (wSq x n i) := by
  obtain ⟨hw, hd, _⟩ := multipliers hi
  have hq : Nat.pow (N n) (24 * i) ≤ 2 ^ growth n :=
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (N_pos n))).trans hw
  have hone : 1 ≤ (2 : ℕ) ^ growth n := Nat.pow_pos (by decide)
  exact ⟨hx.rescale hq hone, hx.rescale hq hd, hx.rescale hw hone⟩

/-- Taking the maximum copies a candidate without multiplying denominators. -/
theorem Fits.next (hx : Fits b x) (hy : Fits b y) (hi : i ≤ count n) :
    Fits (b + growth n) (nextVariance x y n i) := by
  have hw := (hx.windows hi).2.2
  have hone : 1 ≤ (2 : ℕ) ^ growth n := Nat.pow_pos (by decide)
  have hg := hy.rescale hone (multipliers hi).2.2
  unfold nextVariance
  rcases le_total (wSq x n i) (Pick.rescale y 1 (16 * n * n)) with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

variable {m : ℕ} {xs : Fin m → ℚ} {v : ℚ} {f g : Frame m}

theorem Follows.bits (he : Follows f g) (hf : Context xs n f) (hg : Context xs n g)
    (hx : ∀ j, Fits b (xs j)) (hv : Fits b f.variance) :
    Fits (b + growth n) g.variance := by
  have ht := he.finish_lt.trans_le (g.finish_le hg.bounded)
  have hn : 0 < n := by
    have := hf.budget
    unfold Frame.cols at this
    unfold Frame.finish at ht
    omega
  have hi : f.result.index ≤ count n := by
    rw [hf.computed]
    exact (choose_min (f.data xs) f.variance hn).2.1
  have hvar := Option.some.inj (he.variance.symm.trans (hf.variance_eq ht))
  rw [hvar]
  exact hv.next (hx _) hi

/-- At position `i` there have been exactly `i` variance updates. -/
theorem variance_bits_at (ht : Trace xs n (plan xs v n))
    (hx : ∀ j, Fits b (xs j)) (hv : Fits b v) (i : ℕ) (hi : i < (plan xs v n).length) :
    Fits (b + i * growth n) (plan xs v n)[i].variance := by
  induction i with
  | zero =>
    have he : (plan xs v n)[0] = call xs 0 v n := by
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem hi]
      exact head_plan xs v n
    rw [he, Nat.zero_mul, Nat.add_zero]
    exact hv
  | succ i ih =>
    have hp : i < (plan xs v n).length := by omega
    have he := ht.chain.getElem i hi
    rw [Nat.succ_mul, ← Nat.add_assoc]
    exact he.bits (ht.context _ (List.getElem_mem hp)) (ht.context _ (List.getElem_mem hi))
      (fun j => (hx j).mono (Nat.le_add_right _ _)) (ih hp)

/-- No common denominator is required. All stored variances, including
those in the successor fields, fit in the initial bit bound plus `m`
increments. The window computations use at most one further increment. -/
theorem plan_bits (hm : m ≤ n) (hxs : ∀ j, 0 ≤ xs j) (hp : 0 < v)
    (hx : ∀ j, Fits b (xs j)) (hv : Fits b v) :
    ∀ f ∈ plan xs v n,
      (∀ j, Fits b (f.data xs j)) ∧ Fits (b + m * growth n) f.variance ∧
      (∀ u, f.result.variance = some u → Fits (b + m * growth n) u) ∧
      ∀ i ≤ count n,
        Fits (b + (m + 1) * growth n) (qSq f.variance n i) ∧
        Fits (b + (m + 1) * growth n) (rSq f.variance n i) ∧
        Fits (b + (m + 1) * growth n) (wSq f.variance n i) := by
  have ht := plan_trace hm hxs hp
  have bound (f : Frame m) (hf : f ∈ plan xs v n) : Fits (b + m * growth n) f.variance := by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf
    have him := Nat.le_of_lt_succ (hi.trans_le (length_plan xs v n).2)
    exact (variance_bits_at ht hx hv i hi).mono (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ him) _)
  intro f hf
  refine ⟨fun j => hx (offset f.start j), bound f hf, ?_, ?_⟩
  · intro u hu
    have hc := ht.context f hf
    have hproper := lt_of_le_of_ne (f.finish_le hc.bounded) (fun h => by
      rw [hc.terminal.mpr h] at hu
      contradiction)
    obtain ⟨pre, g, post, heq, he⟩ := ht.successor hf hproper
    rw [Option.some.inj (hu.symm.trans he.variance)]
    exact bound g (by rw [heq]; simp)
  · intro i hi
    rw [Nat.succ_mul, ← Nat.add_assoc]
    exact (bound f hf).windows hi

end CVPRelease.Spine
