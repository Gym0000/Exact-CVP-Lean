import GDD.External.SD16.IsolationBounds
import Mathlib.Tactic
open GDD.Lattice GDD.External.SD16 GDD.External
open scoped Classical

namespace CVPRelease.Net
noncomputable def need {n : ℕ} (B : Basis n) (r : ℝ) : ℕ :=
  max (directionCount B r) ⌊r / firstMinimum B.points⌋₊

variable {n p : ℕ} [Fact p.Prime] (B : Basis n) {r : ℝ}
theorem directionTrial (hn : 1 ≤ n) (hr : firstMinimum B.points ≤ r)
    (hp : 32768 * need B r ≤ p)
    (choice : GFH.Residues n p → E n) (hc : ∀ z, IsShortest (kernelLattice B z) (choice z))
    {y : Direction n} (hy : y ∈ directionBall B r) :
    1 / (2*(p:ℝ)) ≤ uniformProb (directionEvent B r choice hc y) := by
  have hnpos : 1 ≤ directionCount B r := directionCount_pos B hn hr
  have hC : 32768 * directionCount B r ≤ p :=
    (Nat.mul_le_mul_left _ (le_max_left ..)).trans hp
  have hun : 101 ≤ p := by omega
  have hmin := GFH.firstMinimum_pos B hn
  have hflen : ⌊r / firstMinimum B.points⌋₊ < p := by
    have hl : 32768 * ⌊r / firstMinimum B.points⌋₊ ≤ p :=
      (Nat.mul_le_mul_left _ (le_max_right ..)).trans hp
    omega
  have hlen := (div_lt_iff₀ hmin).mp (Nat.lt_of_floor_lt hflen)
  have hpR : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hCR : (32768:ℝ) * directionCount B r ≤ p := by exact_mod_cast hC
  have hd := one_direction_of_no_collision B (hmin.le.trans hr) hlen choice hc hy (by
    intro y' hy' b he
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hy'
    have hb : b ≠ 0 := by
      rintro rfl
      exact primitive_reduce_ne_zero y'.property.1 (by simpa using he.symm)
    have bad := collision_lower_count B hun hm hy hne hb he.symm
    linarith only [bad,hCR,hpR])
  apply le_trans _ hd.1
  field_simp
  linarith only [hCR,hpR]
end CVPRelease.Net

open GDD.Lattice GDD.External.SD16 GDD.External
open scoped Classical
namespace CVPRelease.Net
variable {n p : ℕ} [Fact p.Prime] (B : Basis n) (r : ℝ) (y : Direction n)
def Forced (z : GFH.Residues n p) : Prop :=
  ∀ (w : E n) (hw : IsShortest (kernelLattice B z) w),
    ‖w‖ ^ 2 ≤ r ^ 2 ∧ replyDirection B hw = y
theorem hard_ties (hn : 1 ≤ n) {q : ℝ}
    (all : ∀ (f : GFH.Residues n p → E n) (hf : ∀ z, IsShortest (kernelLattice B z) (f z)),
      q ≤ uniformProb (directionEvent B r f hf y)) :
    q ≤ uniformProb {z : GFH.Residues n p | Forced B r y z} := by
  have aux (z : GFH.Residues n p) : ∃ w : E n, ∃ hw : IsShortest (kernelLattice B z) w,
      (‖w‖^2 ≤ r^2 ∧ replyDirection B hw = y) → Forced B r y z := by
    by_cases h : Forced B r y z
    · obtain ⟨w,hw⟩ := primeKernelBasis_shortest_exists B hn z
      exact ⟨w,hw,fun _ => h⟩
    · unfold Forced at h
      rw [not_forall] at h
      obtain ⟨w,hw⟩ := h
      rw [not_forall] at hw
      obtain ⟨v,hv⟩ := hw
      exact ⟨w,v,fun a => False.elim (hv a)⟩
  choose f hf he using aux
  exact (all f hf).trans (uniformProb_mono fun z hz => he z hz)

theorem noisy_direction (hn : 1 ≤ n) (hr : firstMinimum B.points ≤ r)
    (hp : 32768 * CVPRelease.Net.need B r ≤ p) (hy : y ∈ directionBall B r)
    (pr : GFH.Residues n p → ℝ) (hpos : ∀ z, 0 ≤ pr z)
    (hc : ∀ z, Forced B r y z → (2:ℝ)/3 ≤ pr z) :
    1 / (3*(p:ℝ)) ≤ (∑ z, pr z) / (Fintype.card (GFH.Residues n p) : ℝ) := by
  classical
  have h := hard_ties B r y hn (fun f hf =>
    CVPRelease.Net.directionTrial B hn hr hp f hf hy)
  let D := Finset.univ.filter (fun z : GFH.Residues n p => Forced B r y z)
  have eq : {z : GFH.Residues n p | Forced B r y z} = (↑D : Set _) := by
    ext z
    simp [D]
  rw [eq, uniformProb, Set.ncard_coe_finset] at h
  have hsum : (D.card : ℝ) * (2/3) ≤ ∑ z, pr z := by
    calc
      _ = ∑ _z ∈ D, (2/3:ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ z ∈ D, pr z := Finset.sum_le_sum fun z hz => hc z (Finset.mem_filter.mp hz).2
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun z _ _ => hpos z
  calc
    1 / (3*(p:ℝ)) = (1/(2*(p:ℝ))) * (2/3) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 2/3)).trans (by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hsum (by positivity))
end CVPRelease.Net
open GDD.Lattice GDD.External.SD16 GDD.External Finset CVPRelease.Net
open scoped Classical
namespace CVPRelease.Net
variable {n : ℕ} (B : Basis n) {r : ℝ}

noncomputable def withinCount (x : E n) : ℕ :=
  (GFH.lattice_closedBall_finite B.points ‖x‖).toFinset.card

theorem block_count (a : ℕ) (x : E n) (hx : (a:ℝ)*r ≤ ‖x‖) :
    directionCount B r * a ≤ withinCount B x := by
  let s := directionBall B r ×ˢ range a
  let f : Direction n × ℕ → B.points := fun t => B.coords (((t.2:ℤ)+1) • t.1.val)
  have inj : Set.InjOn f ↑s := by
    rintro ⟨y,i⟩ _ ⟨z,j⟩ _ he
    have hij : ((i:ℤ)+1) • y.val = ((j:ℤ)+1) • z.val := B.coords.injective he
    have hyz : y = z := direction_eq_of_zsmul_eq (by omega) (by omega) hij
    subst z
    have hg := congrArg (Finset.univ.gcd : Coeff n → ℤ) hij
    rw [gcd_zsmul, gcd_zsmul, show Finset.univ.gcd y.val = 1 from y.property.1,
      mul_one, mul_one] at hg
    rw [abs_of_pos (by omega), abs_of_pos (by omega)] at hg
    have : i = j := by omega
    rw [this]
  have near : ∀ t ∈ s, ‖(f t : E n)‖ ≤ ‖x‖ := by
    rintro ⟨y,i⟩ ht
    obtain ⟨hy,hi⟩ := mem_product.mp ht
    change ‖B.point (((i:ℤ)+1) • y.val)‖ ≤ _
    rw [norm_point_zsmul,Int.cast_add,Int.cast_one,Int.cast_natCast,abs_of_nonneg (by positivity)]
    have hi' : (i:ℝ)+1 ≤ a := by exact_mod_cast (mem_range.mp hi : i+1 ≤ a)
    exact (mul_le_mul hi' ((mem_directionBall B r y).mp hy) (norm_nonneg _) (by positivity)).trans hx
  have mono : s.image (fun t => (f t : E n)) ⊆
      (GFH.lattice_closedBall_finite B.points ‖x‖).toFinset := by
    intro v hv
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hv
    apply (Set.Finite.mem_toFinset _).mpr
    exact ⟨Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using near t ht), (f t).property⟩
  have inj' : Set.InjOn (fun t => (f t : E n)) ↑s := by
    intro t ht u hu e
    exact inj ht hu (Subtype.ext e)
  have c := card_le_card mono
  rw [card_image_of_injOn inj'] at c
  simpa [s,directionCount, withinCount] using c

theorem both_count (hn : 1 ≤ n) (hr : firstMinimum B.points ≤ r)
    (a : ℕ) (x : E n) (hx : (a:ℝ)*r ≤ ‖x‖) :
    need B r * a ≤ withinCount B x := by
  have hmin := GFH.firstMinimum_pos B hn
  rcases le_total ⌊r / firstMinimum B.points⌋₊ (directionCount B r) with h|h
  · rw [need,max_eq_left h]
    exact block_count B a x hx
  rw [need,max_eq_right h]
  let k := ⌊r / firstMinimum B.points⌋₊
  have hk : (k:ℝ)*firstMinimum B.points ≤ r := (le_div_iff₀ hmin).mp
    (Nat.floor_le (div_nonneg (hmin.le.trans hr) hmin.le))
  have hax : ((k*a:ℕ):ℝ)*firstMinimum B.points ≤ ‖x‖ := by
    rw [Nat.cast_mul, mul_comm (k:ℝ), mul_assoc]
    exact (mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg a)).trans hx
  exact (Nat.le_mul_of_pos_left _ (directionCount_pos B hn le_rfl)).trans (block_count B (k*a) x hax)

end CVPRelease.Net
namespace CVPRelease.Net
theorem point_rank {n p : ℕ} [Fact p.Prime] (B : Basis n)
    (r : ℝ) (y : Direction n) (a : ℕ) (x : E n)
    (hn : 1 ≤ n) (hr : firstMinimum B.points ≤ r) (ha : 1 ≤ a)
    (hx : (a:ℝ)*r ≤ ‖x‖) (hy : y ∈ directionBall B r)
    (hp : 32768 * need B r ≤ p) (hup : p ≤ 131072 * need B r)
    (pr : GFH.Residues n p → ℝ) (hpos : ∀ z, 0 ≤ pr z)
    (hc : ∀ z, Forced B r y z → (2:ℝ)/3 ≤ pr z) :
    1 / (786432 * (withinCount B x : ℝ)) ≤
      ((∑ z, pr z) / (Fintype.card (GFH.Residues n p) : ℝ)) / (2*(a:ℝ)) := by
  have an : (0:ℝ) < a := by exact_mod_cast (show 0 < a from ha)
  have pn : (0:ℝ) < p := by exact_mod_cast (Fact.out : Nat.Prime p).pos
  have h := noisy_direction B r y hn hr hp hy pr hpos hc
  apply le_trans _ (div_le_div_of_nonneg_right h (by positivity : 0 ≤ 2*(a:ℝ)))
  rw [div_div]
  apply one_div_le_one_div_of_le (by positivity)
  have hA : p * a ≤ 131072 * withinCount B x :=
    (Nat.mul_le_mul_right a hup).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (both_count B hn hr a x hx))
  have hb : (p:ℝ) * a ≤ 131072 * (withinCount B x:ℝ) := by exact_mod_cast hA
  nlinarith only [hb]
end CVPRelease.Net
