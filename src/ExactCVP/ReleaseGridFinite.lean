import ExactCVP.ReleaseGridGeometry

/-!
# Ordered admissible widths on an explicit finite grid

The geometric version takes a dyadic bound on the ratio of the target
width to the starting width. The dyadic version constructs both the
starting width and that bound from two integer size bounds.
-/

namespace CVPRelease.Grid

open CVP.GaussianMass

/-- Starting width when the lattice separation is at least 2 to the power -u. -/
def seed (n u : ℕ) : Width := (1, Nat.pow 2 (u+n))

/-- Dyadic height sufficient when the basis norms are at most 2 to the power v. -/
def height (n u v : ℕ) : ℕ := u + n + (2 + n + v)

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] (L : AddSubgroup E)
    {a b n H u v : ℕ} {s₀ r B : ℝ} {q : Width}

/-- Both witnesses are indexed entries in the same finite list. -/
def ContainsPair (G : List Width) (a b : ℕ) : Prop :=
  ∃ i j : Fin G.length, i ≤ j ∧ value G[i] ≤ value G[j] ∧
    Admissible L a (value G[i]) ∧ Admissible L b (value G[j])

theorem containsPair_iff :
    ContainsPair L (grid q n H) a b ↔
      ∃ i j, i ≤ j ∧ j ≤ steps n H ∧
        value (width q n i) ≤ value (width q n j) ∧
        Admissible L a (value (width q n i)) ∧ Admissible L b (value (width q n j)) := by
  have len : (grid q n H).length = steps n H + 1 := grid_length ..
  constructor
  · rintro ⟨i, j, hij, h⟩
    have hj : j.val ≤ steps n H := Nat.le_of_lt_succ (j.isLt.trans_eq len)
    refine ⟨i.val, j.val, hij, hj, ?_⟩
    simpa only [Fin.getElem_fin, grid_get q hj, grid_get q (le_trans hij hj)] using h
  · rintro ⟨i, j, hij, hj, h⟩
    let x : Fin (grid q n H).length := ⟨i, by rw [len]; omega⟩
    let y : Fin (grid q n H).length := ⟨j, by rw [len]; omega⟩
    refine ⟨x, y, hij, ?_⟩
    simpa only [Fin.getElem_fin, x, y, grid_get q hj, grid_get q (hij.trans hj)] using h

theorem seed_value (n u : ℕ) : value (seed n u) = 1 / 2^(u+n) := by
  change ((1:ℕ) : ℝ) / ((2^(u+n) : ℕ) : ℝ) = _
  push_cast
  rfl

theorem seed_small (n u : ℕ) :
    ((n:ℝ)+1) * value (seed n u)^2 ≤ (1 / (2:ℝ)^u)^2 := by
  have hn : (n:ℝ)+1 ≤ (2^n : ℝ) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := n) : n+1 ≤ 2^n)
  have hn' : (n:ℝ)+1 ≤ ((2:ℝ)^n)^2 :=
    hn.trans (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide))
  rw [seed_value, pow_add, one_div_pow, one_div_pow, mul_pow]
  field_simp
  exact hn'

theorem seed_covers (n u v : ℕ) :
    3 * ((n:ℝ) * 2^v) ≤ value (seed n u) * 2 ^ height n u v := by
  have hn : (n:ℝ) ≤ (2:ℝ)^n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  rw [seed_value, height, pow_add _ (u+n), one_div, inv_mul_cancel_left₀ (by positivity),
    pow_add, pow_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (by norm_num) hn (Nat.cast_nonneg _) (by norm_num)) (by positivity)

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology L]

/-- Derive both analytic endpoint conditions on the chosen finite grid.
The dyadic bound is written without division to allow a zero basis bound. -/
theorem grid_endpoints (c : L ≃+ (Fin n → ℤ)) (hn : 0 < n)
    (hs : 0 < s₀) (hr : 0 < r) (gap : Separated L r)
    (small : ((n:ℝ)+1)*s₀^2 ≤ r^2) (hb : 0 ≤ B) (hc : BasisBound L c B)
    (cover : 3 * ((n:ℝ) * B) ≤ s₀ * 2^H) :
    logRatio L s₀ < 1 ∧ (n:ℝ) - 1 ≤ logRatio L (scale s₀ n (steps n H)) := by
  have left := logRatio_small L hs hr gap (by rwa [rank_of_coords L c])
  exact ⟨left, logRatio_large L c hb hc (scale_pos hs _ _)
    (cover.trans (dyadic_coverage hn hs H))⟩

/-- An explicitly bounded pair on the grid for arbitrary real endpoint data. -/
theorem ordered_of_geometry (c : L ≃+ (Fin n → ℤ))
    (hs : 0 < s₀) (hr : 0 < r) (gap : Separated L r)
    (small : ((n:ℝ)+1)*s₀^2 ≤ r^2) (hb : 0 ≤ B) (hc : BasisBound L c B)
    (cover : 3 * ((n:ℝ) * B) ≤ s₀ * 2^H)
    (ha : 0 < a) (hab : a ≤ b) (fit : 17*b < n) :
    ∃ i j, i ≤ j ∧ j ≤ 2*n*H ∧ scale s₀ n i ≤ scale s₀ n j ∧
      Admissible L a (scale s₀ n i) ∧ Admissible L b (scale s₀ n j) := by
  obtain ⟨start, finish⟩ := grid_endpoints L c (by omega) hs hr gap small hb hc cover
  exact ordered_of_endpoints L (rank_of_coords L c).le hs start finish ha hab fit

/-- The analytic witnesses occur in the computed rational list. -/
theorem ordered_grid (c : L ≃+ (Fin n → ℤ))
    (hs : 0 < value q) (hr : 0 < r) (gap : Separated L r)
    (small : ((n:ℝ)+1)*value q^2 ≤ r^2) (hb : 0 ≤ B) (hc : BasisBound L c B)
    (cover : 3 * ((n:ℝ) * B) ≤ value q * 2^H)
    (ha : 0 < a) (hab : a ≤ b) (fit : 17*b < n) :
    ContainsPair L (grid q n H) a b := by
  rw [containsPair_iff]
  simp only [width_value]
  exact ordered_of_geometry L c hs hr gap small hb hc cover ha hab fit

/-- Purely dyadic input bounds suffice, with no supplied analytic endpoints. -/
theorem ordered_dyadic (c : L ≃+ (Fin n → ℤ))
    (gap : Separated L (1 / 2^u)) (hc : BasisBound L c (2^v))
    (ha : 0 < a) (hab : a ≤ b) (fit : 17*b < n) :
    ContainsPair L (grid (seed n u) n (height n u v)) a b :=
  ordered_grid L c (by rw [seed_value]; positivity) (by positivity) gap
    (seed_small n u) (by positivity) hc (seed_covers n u v) ha hab fit

end
end CVPRelease.Grid
