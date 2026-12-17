module

public import CVP.GreedyFlag
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Projected Gaussian mass from the difference of two ranks

We use the actual image under orthogonal projection, with each point
counted once. A section of the projection identifies its fibers with
translates of the intersection with the discarded subspace. It is used
only to reindex the Gaussian series.
-/

@[expose] public section
noncomputable section

namespace CVP.RankGap

open Module
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a w t : ℝ}

def weight (t : ℝ) (x : E) : ℝ := Real.exp (-Real.pi * ‖x‖ ^ 2 / t ^ 2)

def mass (X : Set E) (t : ℝ) : ℝ := ∑' x : X, weight t (x : E)

def shifted (K : AddSubgroup E) (t : ℝ) (y : E) : ℝ :=
  ∑' k : K, weight t (y + k)

def FiniteMass (X : Set E) (t : ℝ) : Prop := Summable fun x : X => weight t (x : E)

def slice (L : AddSubgroup E) (S : Submodule ℝ E) : AddSubgroup E :=
  L ⊓ S.toAddSubgroup

omit [InnerProductSpace ℝ E] in
theorem weight_pos (t : ℝ) (x : E) : 0 < weight t x := Real.exp_pos _

omit [InnerProductSpace ℝ E] in
theorem weight_mono (ha : 0 < a) (haw : a ≤ w) (x : E) : weight a x ≤ weight w x := by
  apply Real.exp_le_exp.mpr
  rw [neg_mul, neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ ha.le haw _)

omit [InnerProductSpace ℝ E] in
theorem FiniteMass.narrow {X : Set E} (hs : FiniteMass X w) (ha : 0 < a) (haw : a ≤ w) :
    FiniteMass X a :=
  Summable.of_nonneg_of_le (fun _ => (weight_pos ..).le) (fun _ => weight_mono ha haw _) hs

omit [InnerProductSpace ℝ E] in
theorem FiniteMass.subset {X Y : Set E} (hs : FiniteMass X t) (hy : Y ⊆ X) :
    FiniteMass Y t := by
  unfold FiniteMass at hs
  have h := hs.comp_injective (Set.inclusion_injective hy)
  exact h

omit [InnerProductSpace ℝ E] in
theorem mass_mono {X Y : Set E} (hs : FiniteMass X t) (hy : Y ⊆ X) :
    mass Y t ≤ mass X t :=
  Summable.tsum_le_tsum_of_inj (Set.inclusion hy) (Set.inclusion_injective hy)
    (fun _ _ => (weight_pos ..).le) (fun _ => le_rfl) (hs.subset hy) hs

omit [InnerProductSpace ℝ E] in
theorem mass_pos {K : AddSubgroup E} (hs : FiniteMass (K : Set E) t) :
    0 < mass (K : Set E) t :=
  Summable.tsum_pos hs (fun _ => (weight_pos ..).le) (0 : K) (weight_pos ..)

variable [FiniteDimensional ℝ E] (L : AddSubgroup E) (S : Submodule ℝ E)

/-- The set of distinct projected points, not the set of representatives. -/
def projected : Set E := Sᗮ.starProjection '' (L : Set E)

def rep (p : projected L S) : E := Classical.choose p.property

private theorem rep_mem (p : projected L S) : rep L S p ∈ L :=
  (Classical.choose_spec p.property).1

private theorem project_rep (p : projected L S) : Sᗮ.starProjection (rep L S p) = p :=
  (Classical.choose_spec p.property).2

private def liftPair (pk : projected L S × slice L S) : L :=
  ⟨rep L S pk.1 + pk.2, L.add_mem (rep_mem L S _) pk.2.property.1⟩

private theorem project_lift (p : projected L S) (k : slice L S) :
    Sᗮ.starProjection (liftPair L S (p, k) : E) = p := by
  change Sᗮ.starProjection (rep L S p + (k : E)) = p
  rw [map_add, project_rep, Submodule.starProjection_orthogonal_val,
    S.starProjection_eq_self_iff.mpr k.property.2, sub_self, add_zero]

/-- Saturation is built into `slice`. The difference from the chosen lift
is in the lattice and has zero orthogonal projection. -/
private def fiberEquiv : projected L S × slice L S ≃ L := by
  apply Equiv.ofBijective (liftPair L S)
  constructor
  · rintro ⟨p, k⟩ ⟨q, j⟩ h
    have he : p = q := by
      apply Subtype.ext
      rw [← project_lift L S p k, h, project_lift]
    subst q
    have hm : rep L S p + (k : E) = rep L S p + (j : E) := congrArg Subtype.val h
    exact Prod.ext rfl (Subtype.ext (add_left_cancel hm))
  · intro x
    let p : projected L S := ⟨Sᗮ.starProjection x, x, x.property, rfl⟩
    have hm : (x : E) - rep L S p ∈ S := by
      have h : Sᗮ.starProjection ((x : E) - rep L S p) = 0 := by
        rw [map_sub, project_rep]
        exact sub_self _
      rw [Submodule.starProjection_orthogonal_val, sub_eq_zero] at h
      exact S.starProjection_eq_self_iff.mp h.symm
    refine ⟨(p, ⟨(x : E) - rep L S p, L.sub_mem x.property (rep_mem L S p), hm⟩), ?_⟩
    apply Subtype.ext
    change rep L S p + ((x : E) - rep L S p) = (x : E)
    rw [add_comm, sub_add_cancel]

private theorem weight_pair (t : ℝ) (p : projected L S) (k : slice L S) :
    weight t (fiberEquiv L S (p, k) : E) =
      weight t (p : E) * weight t (S.starProjection (rep L S p) + k) := by
  have horth : (p : E) ∈ Sᗮ := by
    rw [← project_rep L S p]
    exact Sᗮ.starProjection_apply_mem _
  have hzero := (S.mem_orthogonal' _).mp horth _
    (S.add_mem (S.starProjection_apply_mem (rep L S p)) k.property.2)
  have he : (fiberEquiv L S (p, k) : E) =
      (p : E) + (S.starProjection (rep L S p) + (k : E)) := by
    change rep L S p + (k : E) = _
    rw [← add_assoc, ← project_rep L S p, Submodule.starProjection_orthogonal_val,
      sub_add_cancel]
  rw [he, weight, weight, weight, ← Real.exp_add, norm_add_sq_real, hzero, mul_zero,
    add_zero, mul_add, add_div]

/-- Exact fiber decomposition. Summability of the outer sum is inherited
from the single Gaussian series over the source lattice. -/
theorem mass_fibers (hs : FiniteMass (L : Set E) t) :
    let term := fun p : projected L S =>
      weight t (p : E) * shifted (slice L S) t (S.starProjection (rep L S p))
    Summable term ∧ mass (L : Set E) t = ∑' p, term p := by
  let f := fun x : L => weight t (x : E)
  let g := f ∘ fiberEquiv L S
  have hg : Summable g := (fiberEquiv L S).summable_iff.mpr hs
  have row (p : projected L S) : ∑' k, g (p, k) =
      weight t (p : E) * shifted (slice L S) t (S.starProjection (rep L S p)) := by
    simp only [g, Function.comp_apply, f, weight_pair, tsum_mul_left, shifted]
  constructor
  · exact hg.prod.congr row
  · exact ((fiberEquiv L S).tsum_eq f).symm.trans (hg.tsum_prod.trans (tsum_congr row))

/-- Uniform wide-fiber estimate on the subspace. The same positive
normalizing denominator is used at both widths. -/
def Wide (K : AddSubgroup E) (S : Submodule ℝ E) (d t : ℝ) : Prop :=
  0 < d ∧ ∀ y ∈ S,
    2 / 3 * (t ^ finrank ℝ S / d) ≤ shifted K t y ∧
    shifted K t y ≤ 4 / 3 * (t ^ finrank ℝ S / d)

variable {L S} {d : ℝ}

omit [FiniteDimensional ℝ E] in
private theorem shifted_growth {K : AddSubgroup E} (ha : 0 < a) (hw : 0 < w)
    (h₁ : Wide K S d a) (h₂ : Wide K S d w) {y : E} (hy : y ∈ S) :
    (w / a) ^ finrank ℝ S / 2 * shifted K a y ≤ shifted K w y := by
  have hd := h₁.1
  refine le_trans (mul_le_mul_of_nonneg_left (h₁.2 y hy).2 (by positivity)) ?_
  apply le_trans _ (h₂.2 y hy).1
  rw [div_pow]
  exact le_of_eq (by field_simp; ring)

/-- Width growth on an ambient lattice using the wide estimate only on
its saturated prefix. Projected weights can only increase. -/
theorem growth_by_fibers (ha : 0 < a) (haw : a ≤ w)
    (hs : FiniteMass (L : Set E) w)
    (h₁ : Wide (slice L S) S d a) (h₂ : Wide (slice L S) S d w) :
    (w / a) ^ finrank ℝ S / 2 * mass (L : Set E) a ≤ mass (L : Set E) w := by
  have hw := ha.trans_le haw
  obtain ⟨sa, ma⟩ := mass_fibers L S (hs.narrow ha haw)
  obtain ⟨sw, mw⟩ := mass_fibers L S hs
  rw [ma, mw, ← tsum_mul_left]
  refine (sa.mul_left _).tsum_le_tsum (fun p => ?_) sw
  rw [mul_left_comm]
  refine mul_le_mul (weight_mono ha haw (p : E))
    (shifted_growth ha hw h₁ h₂ (S.starProjection_apply_mem (rep L S p))) ?_
    (weight_pos ..).le
  exact mul_nonneg (by positivity) (tsum_nonneg fun _ => (weight_pos ..).le)

/-- A wide prefix controls the Gaussian sum on the projected lattice.
In particular the projection mass is a convergent series. -/
theorem projection_by_fibers (hs : FiniteMass (L : Set E) w)
    (h : Wide (slice L S) S d w) :
    FiniteMass (projected L S) w ∧
      mass (projected L S) w * (mass (slice L S : Set E) w / 2) ≤ mass (L : Set E) w := by
  have hsub : (slice L S : Set E) ⊆ (L : Set E) := fun _ hx => hx.1
  have hpos : 0 < mass (slice L S : Set E) w / 2 := half_pos (mass_pos (hs.subset hsub))
  have hu := (h.2 0 S.zero_mem).2
  have hc : shifted (slice L S) w 0 = mass (slice L S : Set E) w := by
    simp only [shifted, zero_add, mass]
    rfl
  rw [hc] at hu
  obtain ⟨sw, mw⟩ := mass_fibers L S hs
  have bound (p : projected L S) :
      weight w (p : E) * (mass (slice L S : Set E) w / 2) ≤
        weight w (p : E) * shifted (slice L S) w (S.starProjection (rep L S p)) := by
    apply mul_le_mul_of_nonneg_left _ (weight_pos ..).le
    linarith only [hu, (h.2 _ (S.starProjection_apply_mem (rep L S p))).1]
  have hs' := Summable.of_nonneg_of_le
    (fun _ => mul_nonneg (weight_pos ..).le hpos.le) bound sw
  refine ⟨(summable_mul_right_iff hpos.ne').mp hs', ?_⟩
  rw [mw, mass, ← tsum_mul_right]
  exact hs'.tsum_le_tsum bound sw

variable {S₀ S₁ S₂ : Submodule ℝ E} {C d₀ d₁ : ℝ}

omit [FiniteDimensional ℝ E] in
private theorem slice_subset (L : AddSubgroup E) (S : Submodule ℝ E) :
    (slice L S : Set E) ⊆ (L : Set E) := fun _ hx => hx.1

omit [FiniteDimensional ℝ E] in
private theorem nested_slice (L : AddSubgroup E) (h : S₀ ≤ S₁) :
    slice (slice L S₁) S₀ = slice L S₀ := by
  ext x
  exact ⟨fun hx => ⟨hx.1.1, hx.2⟩, fun hx => ⟨⟨hx.1, h hx.2⟩, hx.2⟩⟩

omit [FiniteDimensional ℝ E] in
/-- Upper comparison using the normalized mass estimate supplied by
Poisson summation on the largest prefix. -/
theorem upper_growth (ha : 0 < a) (haw : a ≤ w) (hC : 0 ≤ C)
    (hs : FiniteMass (L : Set E) w)
    (cap₁ : mass (L : Set E) a ≤ C * mass (slice L S₁ : Set E) a)
    (cap₂ : mass (L : Set E) w ≤ C * mass (slice L S₂ : Set E) w)
    (poisson : mass (slice L S₂ : Set E) w / w ^ finrank ℝ S₂ ≤
      mass (slice L S₂ : Set E) a / a ^ finrank ℝ S₂) :
    mass (L : Set E) w ≤
      C ^ 2 * (w/a) ^ finrank ℝ S₂ * mass (slice L S₁ : Set E) a := by
  have hw := ha.trans_le haw
  have grow : mass (slice L S₂ : Set E) w ≤
      (w/a) ^ finrank ℝ S₂ * mass (slice L S₂ : Set E) a := by
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos ha _),
      mul_comm (w ^ finrank ℝ S₂)]
    exact (div_le_div_iff₀ (pow_pos hw _) (pow_pos ha _)).mp poisson
  have sub := mass_mono (hs.narrow ha haw) (slice_subset L S₂)
  refine cap₂.trans (le_trans (mul_le_mul_of_nonneg_left (grow.trans
    (mul_le_mul_of_nonneg_left (sub.trans cap₁) (by positivity))) hC) ?_)
  exact le_of_eq (by ring)

/-- Projecting away the middle saturated prefix only pays for the rank
increase from the smallest to the largest prefix. The input to `poisson`
is the centered mass of the largest prefix, not a projected mass. -/
theorem rank_gap (ha : 0 < a) (haw : a ≤ w) (hC : 0 ≤ C)
    (h₀₁ : S₀ ≤ S₁) (h₁₂ : S₁ ≤ S₂) (hs : FiniteMass (L : Set E) w)
    (cap₁ : mass (L : Set E) a ≤ C * mass (slice L S₁ : Set E) a)
    (cap₂ : mass (L : Set E) w ≤ C * mass (slice L S₂ : Set E) w)
    (poisson : mass (slice L S₂ : Set E) w / w ^ finrank ℝ S₂ ≤
      mass (slice L S₂ : Set E) a / a ^ finrank ℝ S₂)
    (wa : Wide (slice L S₀) S₀ d₀ a) (ww : Wide (slice L S₀) S₀ d₀ w)
    (wm : Wide (slice L S₁) S₁ d₁ w) :
    FiniteMass (projected L S₁) w ∧
      mass (projected L S₁) w ≤ 4 * C ^ 2 * (w/a) ^ (finrank ℝ S₂ - finrank ℝ S₀) := by
  have hw := ha.trans_le haw
  have hs₁ := hs.subset (slice_subset L S₁)
  have hpos : 0 < mass (slice L S₁ : Set E) a := mass_pos (hs₁.narrow ha haw)
  have up := upper_growth ha haw hC hs cap₁ cap₂ poisson
  rw [← nested_slice L h₀₁] at wa ww
  have low := growth_by_fibers ha haw hs₁ wa ww
  obtain ⟨hproj, lower⟩ := projection_by_fibers hs wm
  have hP : 0 ≤ mass (projected L S₁) w := tsum_nonneg fun _ => (weight_pos ..).le
  have hk := Submodule.finrank_mono (h₀₁.trans h₁₂)
  have scale : (w/a) ^ finrank ℝ S₂ =
      (w/a) ^ (finrank ℝ S₂ - finrank ℝ S₀) * (w/a) ^ finrank ℝ S₀ := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  refine ⟨hproj, (mul_le_mul_iff_left₀ (mul_pos (pow_pos (div_pos hw ha) (finrank ℝ S₀))
    hpos)).mp ?_⟩
  calc
    _ = 4 * (mass (projected L S₁) w *
        ((w / a) ^ finrank ℝ S₀ / 2 * mass (slice L S₁ : Set E) a / 2)) := by ring
    _ ≤ 4 * (mass (L : Set E) w) := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right low (by norm_num)) hP).trans
        lower) (by norm_num)
    _ ≤ _ := (mul_le_mul_of_nonneg_left up (by norm_num : (0:ℝ) ≤ 4)).trans
      (le_of_eq (by rw [scale]; ring))

open CVP.GreedyFlag

/-- The cutoff in the sample table uses the original rank `n` even after
the current suffix has smaller rank. -/
def spaceAt (n : ℕ) (xs : List E) (r : ℝ) := directions (below xs (4 * n * r))

variable {n : ℕ} {xs : List E} {r : ℝ}

omit [FiniteDimensional ℝ E] in
theorem spaceAt_mono (n : ℕ) (xs : List E) (h : r ≤ a) :
    spaceAt n xs r ≤ spaceAt n xs a := by
  apply Submodule.span_mono
  intro x hx
  obtain ⟨hx, hs⟩ := List.mem_filter.mp hx
  exact List.mem_filter.mpr ⟨hx, decide_eq_true ((of_decide_eq_true hs).trans
    (mul_le_mul_of_nonneg_left h (by positivity)))⟩

/-- The constant 64 case on the actual threshold flag. The exponent
uses ranks of filtered input samples and does not depend on a choice of
the integral change of basis. -/
theorem threshold_gap64 (ha : 0 < a) (hra : r ≤ a) (haw : a ≤ w)
    (hs : FiniteMass (L : Set E) w)
    (cap₁ : mass (L : Set E) a ≤ 4 * mass (slice L (spaceAt n xs a) : Set E) a)
    (cap₂ : mass (L : Set E) w ≤ 4 * mass (slice L (spaceAt n xs w) : Set E) w)
    (poisson : mass (slice L (spaceAt n xs w) : Set E) w / w ^ rankAt xs (4 * n * w) ≤
      mass (slice L (spaceAt n xs w) : Set E) a / a ^ rankAt xs (4 * n * w))
    (wa : Wide (slice L (spaceAt n xs r)) (spaceAt n xs r) d₀ a)
    (ww : Wide (slice L (spaceAt n xs r)) (spaceAt n xs r) d₀ w)
    (wm : Wide (slice L (spaceAt n xs a)) (spaceAt n xs a) d₁ w) :
    FiniteMass (projected L (spaceAt n xs a)) w ∧
      mass (projected L (spaceAt n xs a)) w ≤
        64 * (w/a) ^ (rankAt xs (4 * n * w) - rankAt xs (4 * n * r)) := by
  have h := rank_gap ha haw (by norm_num : (0:ℝ) ≤ 4)
    (spaceAt_mono n xs hra) (spaceAt_mono n xs haw) hs cap₁ cap₂ poisson wa ww wm
  rw [show (4:ℝ) * 4^2 = 64 by norm_num] at h
  exact h

/-- When a scale jump keeps the prefix unchanged, a single estimate on
the middle prefix suffices. No comparison between two widths is needed. -/
theorem gap_skip (hs : FiniteMass (L : Set E) w)
    (cap : mass (L : Set E) w ≤ 4 * mass (slice L S : Set E) w)
    (wide : Wide (slice L S) S d w) :
    FiniteMass (projected L S) w ∧ mass (projected L S) w ≤ 8 := by
  obtain ⟨h, bound⟩ := projection_by_fibers hs wide
  have hpos := mass_pos (hs.subset (slice_subset L S))
  refine ⟨h, (mul_le_mul_iff_left₀ (half_pos hpos)).mp ?_⟩
  exact (bound.trans cap).trans (le_of_eq (by ring))

/-- Consecutive windows meet at most at an endpoint. With the left
endpoint excluded and the right endpoint included, a direction can
contribute to at most one rank increase. -/
theorem exists_small_window {m : ℕ} (hm : 0 < m) (hsize : (select xs).length ≤ n)
    (lo hi : ℕ → ℝ) (hsep : ∀ i < m, hi i ≤ lo (i+1)) :
    ∃ i < m, rankAt xs (4 * n * hi i) - rankAt xs (4 * n * lo i) ≤ n / m := by
  have hsub : directions (below xs (4 * n * lo m)) ≤ directions xs :=
    Submodule.span_mono fun _ hx => (List.mem_filter.mp hx).1
  have bound : rankAt xs (4 * n * lo m) ≤ n :=
    (Submodule.finrank_mono hsub).trans ((length_select xs).symm.le.trans hsize)
  by_contra! bad
  have gain (i : ℕ) (hi' : i ≤ m) :
      (n / m + 1) * i ≤ rankAt xs (4 * n * lo i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have inc := bad i hi'
      have step : rankAt xs (4 * n * hi i) ≤ rankAt xs (4 * n * lo (i+1)) :=
        Submodule.finrank_mono (spaceAt_mono n xs (hsep i hi'))
      have prev := ih (Nat.le_of_succ_le hi')
      rw [Nat.mul_succ]
      have nonnegative := Nat.zero_le (n / m)
      omega
  exact (Nat.not_succ_le_self _) ((Nat.le_div_iff_mul_le hm).mpr
    ((gain m le_rfl).trans bound))

/-- Zero-based indexing of the geometric windows in the scale chain. -/
def leafWidth (s N : ℝ) (i : ℕ) : ℝ := s * N ^ (12 * (i + 1))

/-- The windows `(q/N^8, N^2 q]` with consecutive leaf widths satisfy
the separation condition and yield an exact integer rank bound. -/
theorem exists_leaf_width {ℓ : ℕ} {s N : ℝ} (hl : 0 < ℓ) (hs : 0 < s) (hN : 1 ≤ N)
    (hsize : (select xs).length ≤ n) :
    ∃ i < ℓ ^ 3, let q := leafWidth s N i
      rankAt xs (4 * n * (N^2 * q)) - rankAt xs (4 * n * (q / N^8)) ≤ n / ℓ^3 := by
  have hn : 0 < N := zero_lt_one.trans_le hN
  refine exists_small_window (by positivity : 0 < ℓ ^ 3) hsize
    (fun i => leafWidth s N i / N ^ 8) (fun i => N ^ 2 * leafWidth s N i) ?_
  intro i _
  have hp : 0 < leafWidth s N i := by unfold leafWidth; positivity
  have next : leafWidth s N (i + 1) = leafWidth s N i * N ^ 12 := by
    unfold leafWidth
    rw [Nat.mul_add 12 (i+1) 1, Nat.mul_one, pow_add, mul_assoc]
  rw [le_div_iff₀ (by positivity : 0 < N ^ 8), next]
  calc
    _ = leafWidth s N i * N ^ 10 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN (by decide : 10 ≤ 12)) hp.le

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
/-- Explicit exponent before the asymptotic absorption of the rank gap. -/
theorem dyadic_exponent {ℓ n g : ℕ} {q : ℝ} {X : Set E} (hq : 0 < q)
    (hg : g ≤ n / ℓ^3)
    (h : mass X ((2 ^ ℓ : ℝ) ^ 2 * q) ≤
      64 * (((2 ^ ℓ : ℝ) ^ 2 * q) / (q / (2 ^ ℓ : ℝ) ^ 4)) ^ g) :
    mass X ((2 ^ ℓ : ℝ) ^ 2 * q) ≤ (2 : ℝ) ^ (6 + 6 * ℓ * (n / ℓ^3)) := by
  have ratio : ((2 ^ ℓ : ℝ) ^ 2 * q) / (q / (2 ^ ℓ : ℝ) ^ 4) =
      (2 : ℝ) ^ (6 * ℓ) := by
    rw [Nat.mul_comm 6 ℓ, pow_mul]
    field_simp
  rw [ratio, ← pow_mul (2 : ℝ) (6 * ℓ) g, show (64 : ℝ) = 2 ^ 6 by norm_num,
    ← pow_add] at h
  exact h.trans (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ hg) _))

/-- The independent analytic estimates at the three widths of one window.
No bound on the target projection is assumed here. -/
structure WindowEstimates (L : AddSubgroup E) (xs : List E) (n : ℕ) (r a w : ℝ) : Prop where
  summable : FiniteMass (L : Set E) w
  middle : mass (L : Set E) a ≤ 4 * mass (slice L (spaceAt n xs a) : Set E) a
  large : mass (L : Set E) w ≤ 4 * mass (slice L (spaceAt n xs w) : Set E) w
  poisson : mass (slice L (spaceAt n xs w) : Set E) w / w ^ rankAt xs (4 * n * w) ≤
    mass (slice L (spaceAt n xs w) : Set E) a / a ^ rankAt xs (4 * n * w)
  smallWide : ∃ d, Wide (slice L (spaceAt n xs r)) (spaceAt n xs r) d a ∧
    Wide (slice L (spaceAt n xs r)) (spaceAt n xs r) d w
  middleWide : ∃ d, Wide (slice L (spaceAt n xs a)) (spaceAt n xs a) d w

/-- Choose a window from rank data alone. Only the chosen window needs the
analytic estimates, so the algorithm never needs to evaluate a Gaussian sum. -/
theorem exists_light_projection {ℓ : ℕ} {s : ℝ} (hl : 0 < ℓ) (hs : 0 < s)
    (hsize : (select xs).length ≤ n) :
    ∃ i < ℓ ^ 3, let N : ℝ := 2 ^ ℓ
                  let q := leafWidth s N i
                  let r := q / N^8
                  let a := q / N^4
                  let w := N^2 * q
                  rankAt xs (4 * n * w) - rankAt xs (4 * n * r) ≤ n / ℓ^3 ∧
                    ∀ L : AddSubgroup E, WindowEstimates L xs n r a w →
                      FiniteMass (projected L (spaceAt n xs a)) w ∧
                      mass (projected L (spaceAt n xs a)) w ≤
                        (2 : ℝ) ^ (6 + 6 * ℓ * (n / ℓ^3)) := by
  let N : ℝ := 2 ^ ℓ
  have hN : 1 ≤ N := one_le_pow₀ (by norm_num)
  have hn : 0 < N := zero_lt_one.trans_le hN
  obtain ⟨i, hi, gap⟩ := exists_leaf_width hl hs hN hsize
  refine ⟨i, hi, gap, fun L H => ?_⟩
  let q := leafWidth s N i
  have hq : 0 < q := by unfold q leafWidth; positivity
  have hra : q / N ^ 8 ≤ q / N ^ 4 := div_le_div_of_nonneg_left hq.le (by positivity)
    (pow_le_pow_right₀ hN (by decide : 4 ≤ 8))
  have haw : q / N ^ 4 ≤ N ^ 2 * q :=
    (div_le_self hq.le (one_le_pow₀ hN)).trans (le_mul_of_one_le_left hq.le (one_le_pow₀ hN))
  obtain ⟨_, h₁, h₂⟩ := H.smallWide
  obtain ⟨_, h₃⟩ := H.middleWide
  have h := threshold_gap64 (by positivity : 0 < q / N ^ 4) hra haw H.summable
    H.middle H.large H.poisson h₁ h₂ h₃
  exact ⟨h.1, dyadic_exponent hq gap h.2⟩

end CVP.RankGap
