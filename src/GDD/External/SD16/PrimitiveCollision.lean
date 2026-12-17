module

public import GDD.External.SD16.PrimitiveCollisionGeometry
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Module

/-! # The collision criterion

An elementary two-dimensional proof gives the stronger lower bound `p/80`. The
proof counts real directions and then takes their primitive cores in the input lattice.
-/

public section

namespace GDD.External.SD16

open GDD.Lattice

variable {n p : ℕ}

private lemma floor_two_thirds {x : ℝ} (hx : 2 ≤ x) : 2 / 3 * x ≤ (⌊x⌋₊ : ℝ) := by
  by_cases h : x ≤ 3
  · have hf : (2 : ℕ) ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
    have hf' : (2 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hf
    linarith only [h, hf']
  · linarith only [Nat.lt_floor_add_one x, not_le.mp h]

private lemma half_le_max_floor (x : ℝ) : x / 2 ≤ ((max 1 ⌊x⌋₊ : ℕ) : ℝ) := by
  rcases le_total x 2 with h | h
  · have hf : (1 : ℝ) ≤ ((max 1 ⌊x⌋₊ : ℕ) : ℝ) := by exact_mod_cast le_max_left 1 ⌊x⌋₊
    linarith only [h, hf]
  · have hf : (⌊x⌋₊ : ℝ) ≤ ((max 1 ⌊x⌋₊ : ℕ) : ℝ) := by exact_mod_cast le_max_right 1 ⌊x⌋₊
    linarith only [h, hf, Nat.lt_floor_add_one x]

private lemma count_of_balanced_pair (B : Basis n) {r : ℝ} {u v : E n}
    (hu : u ∈ B.points) (hv : v ∈ B.points) (hi : LinearIndependent ℝ ![u, v])
    {t s : ℝ} (ht₀ : 0 < t) (hs₀ : 0 < s) (ht : t ≤ p / 5) (hs : s ≤ 3 * p / 5)
    (hts : t * s ≤ 4 * p) (hp : 0 < p)
    (hbound : ∀ x : ℤ × ℤ, |(x.1 : ℝ)| * t + |(x.2 : ℝ)| * s ≤ p → ‖pairPoint u v x‖ ≤ r) :
    (p : ℝ) / 80 ≤ directionCount B r := by
  classical
  let a := 2 * (p : ℝ) / (5 * t)
  let b := (p : ℝ) / (2 * s)
  let A := ⌊a⌋₊
  let D := max 1 ⌊b⌋₊
  have ha₂ : 2 ≤ a := by
    apply (le_div_iff₀ (by positivity : 0 < 5 * t)).mpr
    linarith only [ht]
  have ha := floor_two_thirds ha₂
  have hb := half_le_max_floor b
  have ha_le : (A : ℝ) * t ≤ 2 * p / 5 := by
    have h := Nat.floor_le (show 0 ≤ a by positivity)
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 5)).mpr
    have ha' : (A : ℝ) * (5 * t) ≤ 2 * p := (le_div_iff₀ (by positivity)).mp h
    linarith only [ha']
  have hb_le : (D : ℝ) * s ≤ 3 * p / 5 := by
    rcases le_total ⌊b⌋₊ 1 with h | h
    · simpa only [D, max_eq_left h, Nat.cast_one, one_mul] using hs
    · have h₁ := Nat.floor_le (show 0 ≤ b by positivity)
      have h₂ : (⌊b⌋₊ : ℝ) * (2 * s) ≤ p := (le_div_iff₀ (by positivity)).mp h₁
      dsimp only [D]
      rw [max_eq_right h]
      linarith only [h₂, Nat.cast_nonneg (α := ℝ) p]
  let S := (Finset.univ : Finset Bool) ×ˢ positiveCoprimePairs A D
  let f (x : Bool × (ℕ × ℕ)) : ℤ × ℤ :=
    (if x.1 then (x.2.1 : ℤ) else -(x.2.1 : ℤ), x.2.2)
  have hdata (x : Bool × (ℕ × ℕ)) (hx : x ∈ S) :
      1 ≤ x.2.1 ∧ x.2.1 ≤ A ∧ 1 ≤ x.2.2 ∧ x.2.2 ≤ D ∧ x.2.1.Coprime x.2.2 := by
    have h := (Finset.mem_product.mp hx).2
    simpa only [positiveCoprimePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      and_assoc] using h
  have hfabs (x : Bool × (ℕ × ℕ)) : (f x).1.natAbs = x.2.1 := by
    cases hb : x.1 <;> simp [f, hb]
  have hfsnd (x : Bool × (ℕ × ℕ)) : (f x).2 = (x.2.2 : ℤ) := rfl
  have hf : Set.InjOn f S := by
    intro x hx y hy hxy
    have hx₀ := (hdata x hx).1
    have h₁ := congrArg (fun z : ℤ × ℤ => z.1.natAbs) hxy
    rw [hfabs, hfabs] at h₁
    have h₂ : x.2.2 = y.2.2 := by
      have he := congrArg Prod.snd hxy
      rw [hfsnd, hfsnd] at he
      exact_mod_cast he
    refine Prod.ext ?_ (Prod.ext h₁ h₂)
    have he := congrArg Prod.fst hxy
    change (if x.1 then (x.2.1 : ℤ) else -(x.2.1 : ℤ)) =
      (if y.1 then (y.2.1 : ℤ) else -(y.2.1 : ℤ)) at he
    cases hx' : x.1 <;> cases hy' : y.1 <;> simp_all
  have hcount : 2 * (positiveCoprimePairs A D).card ≤ directionCount B r := by
    have hcard : (S.image f).card = 2 * (positiveCoprimePairs A D).card := by
      rw [Finset.card_image_of_injOn hf]
      simp [S]
    rw [← hcard]
    apply card_le_directionCount_of_pairs B hu hv hi (S.image f)
    · rintro x hx he
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
      have h := (hdata z hz).2.2.1
      have h' : (f z).2 = 0 := congrArg Prod.snd he
      have h'' := hfsnd z
      omega
    · intro x hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨_, hA, _, hD, _⟩ := hdata z hz
      have h₁ : |((f z).1 : ℝ)| = (z.2.1 : ℝ) := by
        rw [← cast_natAbs_real, hfabs]
      apply hbound
      rw [h₁, hfsnd, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
      have hA' : (z.2.1 : ℝ) ≤ A := by exact_mod_cast hA
      have hD' : (z.2.2 : ℝ) ≤ D := by exact_mod_cast hD
      linarith only [mul_le_mul_of_nonneg_right hA' ht₀.le,
        mul_le_mul_of_nonneg_right hD' hs₀.le, ha_le, hb_le]
    · intro x hx y hy hxy hd
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
      apply hxy
      apply pair_eq_of_pairDet_eq_zero ?_ ?_ ?_ ?_ hd
      · simpa [hfsnd, hfabs] using (hdata z hz).2.2.2.2
      · simpa [hfsnd, hfabs] using (hdata w hw).2.2.2.2
      · rw [hfsnd]; exact_mod_cast (show 0 < z.2.2 by have := (hdata z hz).2.2.1; omega)
      · rw [hfsnd]; exact_mod_cast (show 0 < w.2.2 by have := (hdata w hw).2.2.1; omega)
  have hAB : (p : ℝ) / 60 ≤ (A : ℝ) * D := by
    have h₁ : (2 / 3 * a) * (b / 2) ≤ (A : ℝ) * D :=
      mul_le_mul ha hb (by positivity) (by positivity)
    have he : (2 / 3 * a) * (b / 2) = (p : ℝ) ^ 2 / (15 * (t * s)) := by
      dsimp [a, b]
      field_simp
      ring
    rw [he] at h₁
    apply le_trans _ h₁
    apply (le_div_iff₀ (by positivity)).mpr
    have h := mul_le_mul_of_nonneg_left hts (show 0 ≤ (p : ℝ) / 4 by positivity)
    nlinarith only [h]
  have hc : (2 : ℝ) * (positiveCoprimePairs A D).card ≤ directionCount B r := by exact_mod_cast hcount
  nlinarith only [hc, positiveCoprimePairs_card A D, hAB]

private lemma count_of_unit_skewPair (B : Basis n) {r : ℝ} {u v : E n}
    (hu : u ∈ B.points) (hv : v ∈ B.points) (hi : LinearIndependent ℝ ![u, v])
    (q : ℤ) (w : ℤ × ℤ) (h₁ : |w.1| = 1) (h₂ : |skewSecond p q w| = 1)
    (hbound : ∀ x : ℤ × ℤ, skewSize p q x ≤ p → ‖pairPoint u v x‖ ≤ r) :
    p + 1 ≤ directionCount B r := by
  classical
  let c := skewSecond p q w
  let f (i : ℕ) : ℤ × ℤ := (i : ℤ) • w + (0, -c)
  have hn₁ : w.1 ≠ 0 := fun h => by simp [h] at h₁
  have hn₂ : c ≠ 0 := fun h => by change |c| = 1 at h₂; simp [h] at h₂
  have hf₁ (i : ℕ) : (f i).1 = i * w.1 := by simp [f, Prod.fst_add]
  have hf₂ (i : ℕ) : (f i).2 = i * w.2 - c := by simp [f, Prod.snd_add, sub_eq_add_neg]
  have hf : Function.Injective f := by
    intro i j h
    have he := congrArg Prod.fst h
    rw [hf₁, hf₁] at he
    exact_mod_cast mul_right_cancel₀ hn₁ he
  let S := (Finset.range (p + 1)).image f
  have hc : S.card = p + 1 := by simp [S, Finset.card_image_of_injective _ hf]
  rw [← hc]
  apply card_le_directionCount_of_pairs B hu hv hi S
  · intro x hx hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have h := congrArg Prod.fst hz
    rw [hf₁] at h
    have hi0 : i = 0 := by exact_mod_cast (mul_eq_zero.mp h).resolve_right hn₁
    have h := congrArg Prod.snd hz
    rw [hf₂, hi0] at h
    exact hn₂ (by simpa using h)
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hip : i ≤ p := by have := Finset.mem_range.mp hi; omega
    have h : skewSecond p q (f i) = ((i : ℤ) - p) * c := by
      simp only [skewSecond, hf₁, hf₂]
      dsimp [c, skewSecond]
      ring
    apply hbound
    have h₃ : |((i : ℤ) - p)| = (p : ℤ) - i := by
      rw [abs_of_nonpos (by exact_mod_cast (show (i : ℤ) - p ≤ 0 by omega))]
      ring
    have he : ((skewSize p q (f i) : ℕ) : ℤ) = p := by
      simp only [skewSize, Nat.cast_add, ← Int.abs_eq_natAbs, hf₁, h, abs_mul,
        h₁, show |c| = 1 from h₂, mul_one, abs_of_nonneg (Int.natCast_nonneg i), h₃]
      ring
    exact_mod_cast he.le
  · intro x hx y hy hxy hdet
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    have h : pairDet (f i) (f j) = ((j : ℤ) - i) * w.1 * c := by
      simp only [pairDet, hf₁, hf₂]
      ring
    rw [h] at hdet
    have he := sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hdet).resolve_right hn₂)).resolve_right hn₁)
    exact hxy (congrArg f (by exact_mod_cast he.symm))

private lemma independent_pairPoint {u v : E n} (hind : LinearIndependent ℝ ![u, v])
    {a b : ℤ × ℤ} (hdet : pairDet a b ≠ 0) :
    LinearIndependent ℝ ![pairPoint u v a, pairPoint u v b] := by
  apply LinearIndependent.pair_iff.mpr
  intro s t he
  have h : (s * (a.1 : ℝ) + t * b.1) • u + (s * (a.2 : ℝ) + t * b.2) • v = 0 := by
    convert he using 1
    simp only [pairPoint, ← Int.cast_smul_eq_zsmul ℝ]
    module
  obtain ⟨h₁, h₂⟩ := LinearIndependent.pair_iff.mp hind _ _ h
  have hd : (pairDet a b : ℝ) ≠ 0 := by exact_mod_cast hdet
  constructor
  · apply (mul_eq_zero.mp (show s * (pairDet a b : ℝ) = 0 by
      push_cast [pairDet]
      linear_combination (b.2 : ℝ) * h₁ - (b.1 : ℝ) * h₂)).resolve_right hd
  · apply (mul_eq_zero.mp (show t * (pairDet a b : ℝ) = 0 by
      push_cast [pairDet]
      linear_combination (a.1 : ℝ) * h₂ - (a.2 : ℝ) * h₁)).resolve_right hd

/-- A nonzero modular collision between distinct short directions forces at least `p/80`
short directions. The only modulus size requirement is `101 ≤ p`. -/
theorem collision_lower_count (B : Basis n) {r : ℝ} {x y : Direction n}
    (hp : 101 ≤ p) (hx : x ∈ directionBall B r) (hy : y ∈ directionBall B r) (hne : x ≠ y)
    {a : ZMod p} (ha : a ≠ 0) (h : GFH.reduce n p x.val = a • GFH.reduce n p y.val) :
    (p : ℝ) / 80 ≤ directionCount B r := by
  have hp₀ : 0 < p := by omega
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp₀
  obtain ⟨q, hq⟩ := ZMod.intCast_surjective a
  have hred : GFH.reduce n p (x.val - q • y.val) = 0 := by
    rw [map_sub, map_smul, ← Int.cast_smul_eq_zsmul (ZMod p), hq, h, sub_self]
  obtain ⟨u, hu⟩ := (GFH.reduce_eq_zero_iff _).mp hred
  let U := B.point u
  let V := B.point y.val
  let X := B.point x.val
  have he : (p : ℝ) • U = X - (q : ℝ) • V := by
    have h' := congrArg B.point hu
    rw [point_sub, point_zsmul, point_zsmul, ← Int.cast_smul_eq_zsmul ℝ,
      ← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast] at h'
    exact h'.symm
  have huV : LinearIndependent ℝ ![U, V] := by
    apply LinearIndependent.pair_iff.mpr
    intro s t hst
    have heq : s • X + ((p : ℝ) * t - s * (q : ℝ)) • V = 0 := by
      calc
        _ = s • (X - (q : ℝ) • V) + ((p : ℝ) * t) • V := by module
        _ = (p : ℝ) • (s • U + t • V) := by rw [← he]; module
        _ = 0 := by rw [hst, smul_zero]
    obtain ⟨hs, ht⟩ := LinearIndependent.pair_iff.mp (direction_pair_independent B hne) _ _ heq
    refine ⟨hs, ?_⟩
    rw [hs, zero_mul, sub_zero] at ht
    exact (mul_eq_zero.mp ht).resolve_left hpR.ne'
  have norm_bound (z : ℤ × ℤ) : ‖pairPoint U V z‖ ≤ (skewSize p q z : ℝ) * r / p := by
    apply (le_div_iff₀ hpR).mpr
    rw [mul_comm, ← Real.norm_of_nonneg hpR.le, ← norm_smul]
    have hEq : (p : ℝ) • pairPoint U V z = (z.1 : ℝ) • X + (skewSecond p q z : ℝ) • V := by
      simp only [pairPoint, ← Int.cast_smul_eq_zsmul ℝ, skewSecond, Int.cast_sub, Int.cast_mul,
        Int.cast_natCast, smul_add]
      rw [show (p : ℝ) • ((z.1 : ℝ) • U) = (z.1 : ℝ) • ((p : ℝ) • U) by module, he]
      module
    rw [hEq, cast_skewSize]
    calc
      _ ≤ ‖(z.1 : ℝ) • X‖ + ‖(skewSecond p q z : ℝ) • V‖ := norm_add_le _ _
      _ ≤ |(z.1 : ℝ)| * r + |(skewSecond p q z : ℝ)| * r := by
        simp only [norm_smul, Real.norm_eq_abs]
        exact add_le_add (mul_le_mul_of_nonneg_left ((mem_directionBall B r x).mp hx) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left ((mem_directionBall B r y).mp hy) (abs_nonneg _))
      _ = _ := by ring
  have hr : 0 ≤ r := (norm_nonneg _).trans ((mem_directionBall B r x).mp hx)
  have hB (z : ℤ × ℤ) (hz : (skewSize p q z : ℝ) ≤ p) : ‖pairPoint U V z‖ ≤ r :=
    (norm_bound z).trans ((div_le_iff₀ hpR).mpr (by
      simpa only [mul_comm r] using mul_le_mul_of_nonneg_right hz hr))
  have hq₀ : (q : ZMod p) ≠ 0 := by rwa [hq]
  rcases skewPair_bounds hp hq₀ with ⟨w, h₁, h₂⟩ | ⟨w, z, hdet, hw, hz, h₁, h₂, h₃⟩
  · have hc := count_of_unit_skewPair B (B.point_mem u) (B.point_mem y.val) huV q w h₁ h₂
      (fun z hz => hB z (by exact_mod_cast hz))
    have hc' : (p : ℝ) + 1 ≤ directionCount B r := by exact_mod_cast hc
    linarith only [hc', hpR]
  · have hI := independent_pairPoint huV (show pairDet w z ≠ 0 by rw [hdet]; norm_num)
    apply count_of_balanced_pair B (pairPoint_mem B.points (B.point_mem u) (B.point_mem y.val) w)
      (pairPoint_mem B.points (B.point_mem u) (B.point_mem y.val) z) hI
      (by exact_mod_cast hw) (by exact_mod_cast hz) h₁ h₂ h₃ hp₀
    intro d hd
    have hpoint : pairPoint (pairPoint U V w) (pairPoint U V z) d =
        pairPoint U V (d.1 • w + d.2 • z) := by
      simp only [pairPoint, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        ← Int.cast_smul_eq_zsmul ℝ, Int.cast_add]
      simp only [zsmul_eq_mul, Int.cast_mul]
      module
    rw [hpoint]
    apply hB
    have hadd := skewSize_add_le p q (d.1 • w) (d.2 • z)
    rw [skewSize_zsmul, skewSize_zsmul] at hadd
    have hadd' : (skewSize p q (d.1 • w + d.2 • z) : ℝ) ≤
        ((d.1.natAbs : ℕ) : ℝ) * skewSize p q w + ((d.2.natAbs : ℕ) : ℝ) * skewSize p q z := by
      exact_mod_cast hadd
    exact hadd'.trans (by simpa only [cast_natAbs_real] using hd)

/-- The collision criterion of SD16 Lemma 2.18, for the closed direction ball. -/
theorem collision (B : Basis n) {r : ℝ} {x y : Direction n}
    (hp : 101 ≤ p) (hx : x ∈ directionBall B r) (hy : y ∈ directionBall B r) (hne : x ≠ y)
    {a : ZMod p} (ha : a ≠ 0) (h : GFH.reduce n p x.val = a • GFH.reduce n p y.val) :
    (p : ℝ) / (20 * Real.log p) < directionCount B r := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hlog : 4 < Real.log (p : ℝ) := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2 ^ (6 : ℕ))
      (by exact_mod_cast (show (2 : ℕ) ^ 6 ≤ p by omega) : (2 : ℝ) ^ (6 : ℕ) ≤ p)
    rw [Real.log_pow] at h
    norm_num at h
    linarith only [h, Real.log_two_gt_d9]
  exact (div_lt_div_of_pos_left hp' (by norm_num) (by linarith only [hlog])).trans_le
    (collision_lower_count B hp hx hy hne ha h)

end GDD.External.SD16
