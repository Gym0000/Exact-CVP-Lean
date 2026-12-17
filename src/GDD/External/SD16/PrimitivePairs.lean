module

public import GDD.External.SD16.Primitive
public import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Intervals

/-! # Counting primitive cores along two independent lattice vectors -/

public section

namespace GDD.External.SD16

open GDD.Lattice

variable {n : ℕ}

/-- Two integer coefficients evaluated against a pair of Euclidean vectors. -/
@[expose] def pairPoint (u v : E n) (x : ℤ × ℤ) : E n := x.1 • u + x.2 • v

lemma pairPoint_mem (L : Submodule ℤ (E n)) {u v : E n} (hu : u ∈ L) (hv : v ∈ L)
    (x : ℤ × ℤ) : pairPoint u v x ∈ L :=
  L.add_mem (L.smul_mem _ hu) (L.smul_mem _ hv)

lemma pairPoint_zsmul (u v : E n) (k : ℤ) (x : ℤ × ℤ) :
    pairPoint u v (k • x) = k • pairPoint u v x := by
  simp only [pairPoint, Prod.smul_fst, Prod.smul_snd, smul_add, smul_smul]
  rfl

lemma pairPoint_injective {u v : E n} (h : LinearIndependent ℝ ![u, v]) :
    Function.Injective (pairPoint u v) := by
  intro x y he
  have hz : ((x.1 : ℝ) - y.1) • u + ((x.2 : ℝ) - y.2) • v = 0 := by
    simp only [sub_smul]
    rw [sub_add_sub_comm, sub_eq_zero]
    simpa only [pairPoint, Int.cast_smul_eq_zsmul] using he
  obtain ⟨h₁, h₂⟩ := LinearIndependent.pair_iff.mp h _ _ hz
  exact Prod.ext (by exact_mod_cast sub_eq_zero.mp h₁) (by exact_mod_cast sub_eq_zero.mp h₂)

lemma pairPoint_ne_zero {u v : E n} (h : LinearIndependent ℝ ![u, v]) {x : ℤ × ℤ}
    (hx : x ≠ 0) : pairPoint u v x ≠ 0 := by
  intro hz
  apply hx (pairPoint_injective h _)
  simpa [pairPoint] using hz

/-- Determinant of a pair of two-dimensional integer vectors. -/
@[expose] def pairDet (x y : ℤ × ℤ) : ℤ := x.1 * y.2 - x.2 * y.1

/-- A finite family with pairwise nonzero determinants gives distinct primitive cores in `B`. -/
theorem card_le_directionCount_of_pairs (B : Basis n) {r : ℝ} {u v : E n}
    (hu : u ∈ B.points) (hv : v ∈ B.points) (hind : LinearIndependent ℝ ![u, v])
    (S : Finset (ℤ × ℤ)) (h0 : ∀ x ∈ S, x ≠ 0) (hr : ∀ x ∈ S, ‖pairPoint u v x‖ ≤ r)
    (hd : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → pairDet x y ≠ 0) : S.card ≤ directionCount B r := by
  classical
  let f (x : {x // x ∈ S}) := primitiveCore B (pairPoint u v x.val) (pairPoint_mem B.points hu hv _)
    (pairPoint_ne_zero hind (h0 _ x.property))
  rw [← Finset.card_attach (s := S)]
  refine Finset.card_le_card_of_injOn f (fun x _ => (mem_directionBall B r _).mpr
    ((norm_primitiveCore_le B _ _).trans (hr _ x.property))) ?_
  intro x _ y _ hxy
  obtain ⟨a, ha, hxa⟩ := primitiveCore_factor B (pairPoint_mem B.points hu hv x.val)
    (pairPoint_ne_zero hind (h0 _ x.property))
  obtain ⟨b, hb, hyb⟩ := primitiveCore_factor B (pairPoint_mem B.points hu hv y.val)
    (pairPoint_ne_zero hind (h0 _ y.property))
  change f x = f y at hxy
  change pairPoint u v x.val = a • B.point (f x).val at hxa
  change pairPoint u v y.val = b • B.point (f y).val at hyb
  have he : b • x.val = a • y.val := pairPoint_injective hind (by
    rw [pairPoint_zsmul, pairPoint_zsmul, hxa, hyb, hxy, smul_smul, smul_smul, mul_comm])
  apply Subtype.ext
  by_contra hne
  apply hd _ x.property _ y.property hne
  have h₁ : b * x.val.1 = a * y.val.1 := congrArg Prod.fst he
  have h₂ : b * x.val.2 = a * y.val.2 := congrArg Prod.snd he
  apply (mul_eq_zero.mp ?_).resolve_left hb
  unfold pairDet
  linear_combination y.val.2 * h₁ - y.val.1 * h₂

private lemma dvd_snd_of_pairDet_eq_zero {x y : ℤ × ℤ}
    (hx : x.1.natAbs.Coprime x.2.natAbs) (h : pairDet x y = 0) : x.2 ∣ y.2 := by
  have hg : (Int.gcd x.1 x.2 : ℤ) = 1 := by exact_mod_cast hx
  have hb := Int.gcd_eq_gcd_ab x.1 x.2
  rw [hg] at hb
  refine ⟨Int.gcdA x.1 x.2 * y.1 + Int.gcdB x.1 x.2 * y.2, ?_⟩
  unfold pairDet at h
  linear_combination y.2 * hb + Int.gcdA x.1 x.2 * h

lemma pair_eq_of_pairDet_eq_zero {x y : ℤ × ℤ} (hx : x.1.natAbs.Coprime x.2.natAbs)
    (hy : y.1.natAbs.Coprime y.2.natAbs) (hx₂ : 0 < x.2) (hy₂ : 0 < y.2)
    (h : pairDet x y = 0) : x = y := by
  have h' : pairDet y x = 0 := by unfold pairDet at *; linarith only [h]
  have h₂ := le_antisymm (Int.le_of_dvd hy₂ (dvd_snd_of_pairDet_eq_zero hx h))
    (Int.le_of_dvd hx₂ (dvd_snd_of_pairDet_eq_zero hy h'))
  refine Prod.ext ?_ h₂
  unfold pairDet at h
  apply mul_right_cancel₀ hy₂.ne'
  rw [h₂, sub_eq_zero] at h
  simpa only [mul_comm y.2] using h

/-- Positive coprime coordinate pairs in an axis-aligned integer rectangle. -/
@[expose] def positiveCoprimePairs (A B : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 A) ×ˢ (Finset.Icc 1 B)).filter fun x => x.1.Coprime x.2

private lemma sum_inv_sq_avoiding_four (N : ℕ) :
    (∑ d ∈ (Finset.Icc 2 N).erase 4, (1 : ℝ) / (d : ℝ) ^ 2) ≤ 5 / 8 := by
  let f (d : ℕ) : ℝ := 1 / (d : ℝ) ^ 2
  have htail (k : ℕ) : (∑ i ∈ Finset.range k, f (i + 6)) ≤
      1 / 5 - 1 / ((k : ℝ) + 5) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      have h (x : ℝ) (hx : 0 < x) : 1 / (x + 1) ^ 2 ≤ 1 / x - 1 / (x + 1) := by
        have hx' : 0 < x + 1 := by positivity
        calc
          _ ≤ 1 / (x * (x + 1)) := by
            apply one_div_le_one_div_of_le (by positivity)
            nlinarith
          _ = _ := by field_simp; ring
      have h' := h ((k : ℝ) + 5) (by positivity)
      simp only [f, Nat.cast_add, Nat.cast_ofNat] at *
      rw [show (k : ℝ) + 5 + 1 = (k : ℝ) + 6 by ring] at h'
      rw [show (k : ℝ) + 1 + 5 = (k : ℝ) + 6 by ring]
      linarith only [ih, h']
  let S : Finset ℕ := {2, 3, 5}
  let T := (Finset.range N).map ⟨fun d => d + 6, fun x y h => Nat.add_right_cancel h⟩
  have hsub : (Finset.Icc 2 N).erase 4 ⊆ S ∪ T := by
    intro d hd
    rw [Finset.mem_erase, Finset.mem_Icc] at hd
    by_cases h : d < 6
    · have hd' : d = 2 ∨ d = 3 ∨ d = 5 := by omega
      rcases hd' with rfl | rfl | rfl <;> simp [S]
    · apply Finset.mem_union_right
      refine Finset.mem_map.mpr ⟨d - 6, Finset.mem_range.mpr (by omega), ?_⟩
      change d - 6 + 6 = d
      omega
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro d hd ht
    have hsmall : d = 2 ∨ d = 3 ∨ d = 5 := by simpa [S] using hd
    have hlt : d < 6 := by omega
    obtain ⟨k, _, hk⟩ := Finset.mem_map.mp ht
    change k + 6 = d at hk
    omega
  calc
    _ ≤ ∑ d ∈ S ∪ T, f d := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => by positivity
    _ = (∑ d ∈ S, f d) + ∑ d ∈ Finset.range N, f (d + 6) := by
      rw [Finset.sum_union hdisj, Finset.sum_map]
      rfl
    _ ≤ 5 / 8 := by
      have h := htail N
      have hpos : 0 ≤ 1 / ((N : ℝ) + 5) := by positivity
      have hS : (∑ d ∈ S, f d) = 361 / 900 := by norm_num [S, f]
      rw [hS]
      linarith

/-- At least three eighths of the positive integer pairs in a rectangle are coprime.
The bound is absolute, by counting common divisors and omitting 4, whose multiples are already
counted at 2. -/
theorem positiveCoprimePairs_card (A B : ℕ) :
    (3 / 8 : ℝ) * A * B ≤ (positiveCoprimePairs A B).card := by
  classical
  let S := (Finset.Icc 1 A) ×ˢ (Finset.Icc 1 B)
  let D := (Finset.Icc 2 A).erase 4
  let bad d := ((Finset.Icc 1 A).filter (d ∣ ·)) ×ˢ ((Finset.Icc 1 B).filter (d ∣ ·))
  have hbad : S \ positiveCoprimePairs A B ⊆ D.biUnion bad := by
    intro x hx
    have hmem := (Finset.mem_sdiff.mp hx).1
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hmem
    have hg : ¬ x.1.Coprime x.2 := by
      intro h
      exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨hmem, h⟩)
    let g := x.1.gcd x.2
    have hg₂ : 2 ≤ g := by
      have hp := (Finset.mem_Icc.mp ha).1
      have h₁ : g ≠ 1 := hg
      have h₀ : g ≠ 0 := fun h => by
        have := Nat.gcd_dvd_left x.1 x.2
        rw [show x.1.gcd x.2 = 0 from h, Nat.zero_dvd] at this
        omega
      omega
    let d := if g = 4 then 2 else g
    have hdg : d ∣ g := by dsimp [d]; split <;> simp_all
    have hda : d ∣ x.1 := hdg.trans (Nat.gcd_dvd_left _ _)
    have hdb : d ∣ x.2 := hdg.trans (Nat.gcd_dvd_right _ _)
    have hd₀ : 2 ≤ d := by dsimp [d]; split <;> omega
    have hd₁ : d ≠ 4 := by dsimp [d]; split <;> omega
    have hdA := (Nat.le_of_dvd (Finset.mem_Icc.mp ha).1 hda).trans (Finset.mem_Icc.mp ha).2
    exact Finset.mem_biUnion.mpr ⟨d, Finset.mem_erase.mpr ⟨hd₁, Finset.mem_Icc.mpr ⟨hd₀, hdA⟩⟩,
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨ha, hda⟩, Finset.mem_filter.mpr ⟨hb, hdb⟩⟩⟩
  have hcount (N d : ℕ) : ((Finset.Icc 1 N).filter (d ∣ ·)).card = N / d := by
    convert Nat.card_multiples' N d using 2
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    omega
  have hbound : ((S \ positiveCoprimePairs A B).card : ℝ) ≤ (A : ℝ) * B * (5 / 8) := by
    calc
      _ ≤ ∑ d ∈ D, ((bad d).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hbad).trans Finset.card_biUnion_le
      _ ≤ ∑ d ∈ D, (A : ℝ) * B * (1 / (d : ℝ) ^ 2) := by
        apply Finset.sum_le_sum
        intro d hd
        have hdp : (0 : ℝ) < d := by
          have := (Finset.mem_Icc.mp (Finset.mem_erase.mp hd).2).1
          exact_mod_cast (show 0 < d by omega)
        have hdiv (N : ℕ) : ((N / d : ℕ) : ℝ) ≤ N / (d : ℝ) := by
          apply (le_div_iff₀ hdp).mpr
          exact_mod_cast Nat.div_mul_le_self N d
        simp only [bad, Finset.card_product, hcount, Nat.cast_mul]
        calc
          _ ≤ ((A : ℝ) / d) * ((B : ℝ) / d) :=
            mul_le_mul (hdiv _) (hdiv _) (by positivity) (by positivity)
          _ = _ := by ring
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_inv_sq_avoiding_four A) (by positivity)
  have hS : (S.card : ℝ) = (A : ℝ) * B := by simp [S]
  have hsub : positiveCoprimePairs A B ⊆ S := Finset.filter_subset _ _
  rw [Finset.cast_card_sdiff hsub, hS] at hbound
  linarith

end GDD.External.SD16
