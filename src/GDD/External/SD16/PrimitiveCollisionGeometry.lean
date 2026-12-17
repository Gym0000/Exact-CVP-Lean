module

public import GDD.External.SD16.PrimitivePairs
public import GDD.External.GFH.FiniteField
import Mathlib.Algebra.Order.Floor.Ring

/-! # A two-dimensional coefficient lattice for a modular collision -/

public section

namespace GDD.External.SD16

/-- The second coordinate of the integer pair under the map `(a,b) ↦ (a,pb-qa)`. -/
@[expose] def skewSecond (p : ℕ) (q : ℤ) (x : ℤ × ℤ) : ℤ := (p : ℤ) * x.2 - q * x.1

/-- The ℓ¹ size in the coordinates `(a,pb-qa)`. -/
@[expose] def skewSize (p : ℕ) (q : ℤ) (x : ℤ × ℤ) : ℕ := x.1.natAbs + (skewSecond p q x).natAbs

lemma cast_natAbs_real (x : ℤ) : (x.natAbs : ℝ) = |(x : ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

lemma cast_skewSize (p : ℕ) (q : ℤ) (x : ℤ × ℤ) :
    (skewSize p q x : ℝ) = |(x.1 : ℝ)| + |(skewSecond p q x : ℝ)| := by
  simp only [skewSize, Nat.cast_add, cast_natAbs_real]

private lemma skewSize_pos {p : ℕ} (hp : 0 < p) (q : ℤ) {x : ℤ × ℤ} (hx : x ≠ 0) :
    0 < skewSize p q x := by
  by_contra! h
  simp only [Nat.le_zero, skewSize, add_eq_zero, Int.natAbs_eq_zero] at h
  apply hx (Prod.ext h.1 ?_)
  have hp' : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
  have he := h.2
  rw [skewSecond, h.1, mul_zero, sub_zero] at he
  exact (mul_eq_zero.mp he).resolve_left hp'

lemma skewSize_zsmul (p : ℕ) (q k : ℤ) (x : ℤ × ℤ) :
    skewSize p q (k • x) = k.natAbs * skewSize p q x := by
  have he : skewSecond p q (k • x) = k * skewSecond p q x := by
    unfold skewSecond
    change (p : ℤ) * (k * x.2) - q * (k * x.1) = _
    ring
  simp only [skewSize, Prod.smul_fst, he, Nat.mul_add]
  change (k * x.1).natAbs + _ = _
  rw [Int.natAbs_mul, Int.natAbs_mul]

lemma skewSize_add_le (p : ℕ) (q : ℤ) (x y : ℤ × ℤ) :
    skewSize p q (x + y) ≤ skewSize p q x + skewSize p q y := by
  have he : skewSecond p q (x + y) = skewSecond p q x + skewSecond p q y := by
    simp only [skewSecond, Prod.fst_add, Prod.snd_add]
    ring
  unfold skewSize
  rw [he, Prod.fst_add]
  have h₁ := Int.natAbs_add_le x.1 y.1
  have h₂ := Int.natAbs_add_le (skewSecond p q x) (skewSecond p q y)
  omega

private lemma exists_shortest_skewPair (p : ℕ) (q : ℤ) :
    ∃ u : ℤ × ℤ, u ≠ 0 ∧ ∀ x : ℤ × ℤ, x ≠ 0 → skewSize p q u ≤ skewSize p q x := by
  classical
  let ex : ∃ t : ℕ, ∃ x : ℤ × ℤ, x ≠ 0 ∧ skewSize p q x = t :=
    ⟨skewSize p q (1, 0), (1, 0), by decide, rfl⟩
  obtain ⟨u, h0, hu⟩ := Nat.find_spec ex
  exact ⟨u, h0, fun x hx => hu ▸ Nat.find_min' ex ⟨x, hx, rfl⟩⟩

private lemma det_one_of_shortest_skewPair {p : ℕ} (hp : 0 < p) {q : ℤ} {u : ℤ × ℤ}
    (hu : u ≠ 0) (hmin : ∀ x : ℤ × ℤ, x ≠ 0 → skewSize p q u ≤ skewSize p q x) :
    ∃ v : ℤ × ℤ, pairDet u v = 1 := by
  have hg : 0 < Int.gcd u.1 u.2 := by
    rw [Nat.pos_iff_ne_zero, ne_eq, Int.gcd_eq_zero_iff]
    exact fun h => hu (Prod.ext h.1 h.2)
  obtain ⟨a, b, hab, h₁, h₂⟩ := Int.exists_gcd_one hg
  let v : ℤ × ℤ := (a, b)
  have hv : v ≠ 0 := by
    intro h
    have ha : a = 0 := congrArg Prod.fst h
    have hb : b = 0 := congrArg Prod.snd h
    simp [ha, hb] at hab
  have huv : u = (Int.gcd u.1 u.2 : ℤ) • v := by
    apply Prod.ext
    · change u.1 = _ * a
      simpa only [mul_comm] using h₁
    · change u.2 = _ * b
      simpa only [mul_comm] using h₂
  have hm := hmin v hv
  nth_rw 1 [huv] at hm
  rw [skewSize_zsmul, Int.natAbs_natCast] at hm
  have he : Int.gcd u.1 u.2 = 1 := by
    have hm' : Int.gcd u.1 u.2 * skewSize p q v ≤ 1 * skewSize p q v := by simpa using hm
    have h := Nat.le_of_mul_le_mul_right hm' (skewSize_pos hp q hv)
    omega
  have hbz := Int.gcd_eq_gcd_ab u.1 u.2
  rw [he, Int.natCast_one] at hbz
  refine ⟨(-Int.gcdB u.1 u.2, Int.gcdA u.1 u.2), ?_⟩
  simp only [pairDet]
  linarith only [hbz]

private lemma exists_centered_add_integer {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    ∃ k : ℤ, |b + k * a| ≤ |a| / 2 := by
  let k : ℤ := ⌊-b / a + 1 / 2⌋
  have h₁ : (k : ℝ) ≤ -b / a + 1 / 2 := Int.floor_le _
  have h₂ : -b / a + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
  refine ⟨k, ?_⟩
  rw [show b + k * a = (b / a + k) * a by field_simp]
  rw [abs_mul, show |a| / 2 = (1 / 2 : ℝ) * |a| by ring]
  refine mul_le_mul_of_nonneg_right (abs_le.mpr ⟨?_, ?_⟩) (abs_nonneg _)
  · rw [neg_div] at h₂
    linarith only [h₂]
  · rw [neg_div] at h₁
    linarith only [h₁]

private lemma abs_fourth_le {a b c d P : ℝ} (ha : a ≠ 0) (hd : |a * d - c * b| = P)
    (hb : |b| ≤ |a| / 2) : |d| ≤ P / |a| + |c| / 2 := by
  have hap : 0 < |a| := abs_pos.mpr ha
  refine le_of_mul_le_mul_right ?_ hap
  calc
    |d| * |a| = |(a * d - c * b) + c * b| := by rw [sub_add_cancel, abs_mul, mul_comm]
    _ ≤ P + |c| * |b| := by simpa only [hd, abs_mul] using abs_add_le (a * d - c * b) (c * b)
    _ ≤ P + |c| * (|a| / 2) := by gcongr
    _ = (P / |a| + |c| / 2) * |a| := by field_simp

private lemma skew_det_real (p : ℕ) (q : ℤ) (u v : ℤ × ℤ) :
    (u.1 : ℝ) * (skewSecond p q v : ℝ) - (skewSecond p q u : ℝ) * (v.1 : ℝ) =
      (p : ℝ) * (pairDet u v : ℝ) := by
  simp only [skewSecond, pairDet, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  ring

private lemma skew_add_smul (p : ℕ) (q : ℤ) (u v : ℤ × ℤ) (k : ℤ) :
    (skewSecond p q (v + k • u) : ℝ) = (skewSecond p q v : ℝ) + k * (skewSecond p q u : ℝ) := by
  unfold skewSecond
  change ((p : ℤ) * (v.2 + k * u.2) - q * (v.1 + k * u.1) : ℤ) = (_ : ℝ)
  push_cast
  ring

private lemma reduced_skew_complement {p : ℕ} (hp : 0 < p) (q : ℤ) {u v : ℤ × ℤ}
    (hdet : pairDet u v = 1) : ∃ v' : ℤ × ℤ, pairDet u v' = 1 ∧
    (skewSize p q v' : ℝ) ≤ (skewSize p q u : ℝ) / 2 +
      (p : ℝ) / max |(u.1 : ℝ)| |(skewSecond p q u : ℝ)| := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hadd (k : ℤ) : pairDet u (v + k • u) = 1 := by
    unfold pairDet at *
    change u.1 * (v.2 + k * u.2) - u.2 * (v.1 + k * u.1) = 1
    linear_combination hdet
  have hdet' (k : ℤ) : |(u.1 : ℝ) * (skewSecond p q (v + k • u) : ℝ) -
      (skewSecond p q u : ℝ) * ((v + k • u).1 : ℝ)| = p := by
    rw [skew_det_real, hadd, Int.cast_one, mul_one, abs_of_pos hp']
  rcases le_total |(skewSecond p q u : ℝ)| |(u.1 : ℝ)| with h | h
  · have hu : (u.1 : ℝ) ≠ 0 := by
      intro he
      have hzero : (skewSecond p q u : ℝ) = 0 := by simpa [he] using h
      have hbad := hdet' 0
      simp [he, hzero] at hbad
      exact hp'.ne' hbad.symm
    obtain ⟨k, hk⟩ := exists_centered_add_integer hu (v.1 : ℝ)
    let v' := v + k • u
    have hk' : |(v'.1 : ℝ)| ≤ |(u.1 : ℝ)| / 2 := by
      change |((v.1 + k * u.1 : ℤ) : ℝ)| ≤ _
      simpa only [Int.cast_add, Int.cast_mul] using hk
    have hs := abs_fourth_le hu (hdet' k) hk'
    refine ⟨v', hadd k, ?_⟩
    rw [cast_skewSize, cast_skewSize, max_eq_left h]
    linarith only [hk', hs]
  · have hu : (skewSecond p q u : ℝ) ≠ 0 := by
      intro he
      have hzero : (u.1 : ℝ) = 0 := by simpa [he] using h
      have hbad := hdet' 0
      simp [he, hzero] at hbad
      exact hp'.ne' hbad.symm
    obtain ⟨k, hk⟩ := exists_centered_add_integer hu (skewSecond p q v : ℝ)
    let v' := v + k • u
    have hk' : |(skewSecond p q v' : ℝ)| ≤ |(skewSecond p q u : ℝ)| / 2 := by
      simpa only [v', skew_add_smul] using hk
    have he : |(skewSecond p q u : ℝ) * (v'.1 : ℝ) -
        (u.1 : ℝ) * (skewSecond p q v' : ℝ)| = p := by rw [abs_sub_comm]; exact hdet' k
    have hs := abs_fourth_le hu he hk'
    refine ⟨v', hadd k, ?_⟩
    rw [cast_skewSize, cast_skewSize, max_eq_right h]
    linarith only [hk', hs]

/-- Either the skew lattice has a vector with both absolute coordinates one, or it has a
unimodular pair with ℓ¹ sizes `t ≤ p/5`, `s ≤ 3p/5`, and `ts ≤ 4p`.
The constants are absolute for `p ≥ 101`. -/
theorem skewPair_bounds {p : ℕ} (hp : 101 ≤ p) {q : ℤ} (hq : (q : ZMod p) ≠ 0) :
    (∃ u : ℤ × ℤ, |u.1| = 1 ∧ |skewSecond p q u| = 1) ∨
    ∃ u v : ℤ × ℤ, pairDet u v = 1 ∧
      0 < skewSize p q u ∧ 0 < skewSize p q v ∧
      (skewSize p q u : ℝ) ≤ p / 5 ∧ (skewSize p q v : ℝ) ≤ 3 * p / 5 ∧
      (skewSize p q u : ℝ) * skewSize p q v ≤ 4 * p := by
  have hp0 : 0 < p := by omega
  have hp100 : (100 : ℝ) ≤ p := by exact_mod_cast (show 100 ≤ p by omega)
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp0
  obtain ⟨u, hu, hmin⟩ := exists_shortest_skewPair p q
  let a : ℤ := u.1
  let c : ℤ := skewSecond p q u
  by_cases hab : (2 : ℝ) ≤ max |(a : ℝ)| |(c : ℝ)|
  · right
    obtain ⟨v, hd⟩ := det_one_of_shortest_skewPair hp0 hu hmin
    obtain ⟨v', hd', hs⟩ := reduced_skew_complement hp0 q hd
    have hv' : v' ≠ 0 := by
      intro hz
      simp [hz, pairDet] at hd'
    refine ⟨u, v', hd', skewSize_pos hp0 q hu, skewSize_pos hp0 q hv', ?_⟩
    let t : ℝ := skewSize p q u
    let s : ℝ := skewSize p q v'
    let m : ℝ := max |(a : ℝ)| |(c : ℝ)|
    have hm : 0 < m := by change 0 < max _ _; linarith only [hab]
    have ht : 0 ≤ t := Nat.cast_nonneg _
    have ht' : t ≤ s := by
      change (skewSize p q u : ℝ) ≤ (skewSize p q v' : ℝ)
      exact_mod_cast hmin v' hv'
    have htm : t ≤ 2 * m := by
      rw [show t = |(a : ℝ)| + |(c : ℝ)| from cast_skewSize p q u]
      linarith only [le_max_left |(a : ℝ)| |(c : ℝ)|, le_max_right |(a : ℝ)| |(c : ℝ)|]
    change s ≤ t / 2 + (p : ℝ) / m at hs
    have hsm : s * m ≤ t / 2 * m + p := by
      have hh := mul_le_mul_of_nonneg_right hs hm.le
      rwa [add_mul, div_mul_cancel₀ _ hm.ne'] at hh
    have htm' : t * m / 2 ≤ p := by nlinarith only [hsm, mul_le_mul_of_nonneg_right ht' hm.le]
    have htt : t ^ 2 ≤ 4 * p := by
      nlinarith only [htm', mul_le_mul_of_nonneg_left htm ht]
    have htP : t ≤ (p : ℝ) / 5 := by
      apply le_of_not_gt
      intro h
      have hsquare := (sq_lt_sq₀ (show 0 ≤ (p : ℝ) / 5 by positivity) ht).mpr h
      have hprod := mul_le_mul_of_nonneg_right hp100 hp'.le
      nlinarith only [htt, hsquare, hprod]
    have hdiv : (p : ℝ) / m ≤ p / 2 := by
      exact div_le_div_of_nonneg_left hp'.le (by norm_num) hab
    have hts : t * s ≤ 4 * p := by
      have h := mul_le_mul_of_nonneg_left hs ht
      have hratio : t * ((p : ℝ) / m) ≤ 2 * p := by
        rw [← mul_div_assoc]
        apply (div_le_iff₀ hm).mpr
        nlinarith only [mul_le_mul_of_nonneg_right htm hp'.le]
      nlinarith only [h, hratio, htt]
    exact ⟨htP, by linarith only [hs, htP, hdiv], hts⟩
  · left
    have hmax : max |(a : ℝ)| |(c : ℝ)| < 2 := lt_of_not_ge hab
    have ha : |a| ≤ 1 := by
      have h := (le_max_left |(a : ℝ)| |(c : ℝ)|).trans_lt hmax
      have h' : |a| < (2 : ℤ) := by exact_mod_cast h
      omega
    have hc : |c| ≤ 1 := by
      have h := (le_max_right |(a : ℝ)| |(c : ℝ)|).trans_lt hmax
      have h' : |c| < (2 : ℤ) := by exact_mod_cast h
      omega
    have ha0 : a ≠ 0 := by
      intro hz
      have hcz : c = (p : ℤ) * u.2 := by simp [c, skewSecond, ← show a = u.1 from rfl, hz]
      rw [hcz, abs_mul, abs_of_nonneg (Int.natCast_nonneg p)] at hc
      have hb0 : u.2 ≠ 0 := fun h => hu (Prod.ext hz h)
      have hbabs : 1 ≤ |u.2| := by
        have := abs_pos.mpr hb0
        omega
      have hpi : (2 : ℤ) ≤ p := by exact_mod_cast (show 2 ≤ p by omega)
      nlinarith only [hc, mul_le_mul_of_nonneg_left hbabs (Int.natCast_nonneg p), hpi]
    have ha1 : |a| = 1 := by have := abs_pos.mpr ha0; omega
    have hc0 : c ≠ 0 := by
      intro hz
      have he : (c : ZMod p) = -(q : ZMod p) * (a : ZMod p) := by
        simp [c, a, skewSecond, Int.cast_sub, Int.cast_mul]
      have hcases : a = 1 ∨ a = -1 := (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp ha1
      rcases hcases with e | e <;> simp [e, hz, hq, eq_comm] at he
    have hc₁ : |c| = 1 := by have := abs_pos.mpr hc0; omega
    exact ⟨u, ha1, hc₁⟩

end GDD.External.SD16
