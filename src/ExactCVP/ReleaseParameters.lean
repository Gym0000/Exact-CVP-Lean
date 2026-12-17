import CVP.ChargedSchedule
import Mathlib.Tactic
open CVP.Parameters
noncomputable section
namespace CVPRelease.Schedule
def threshold (ρ δ : ℝ) : ℝ :=
  max (1 / (1000 * δ)) (137 / (100000 * (1 - ρ)))
def chooseK (ρ δ : ℝ) : ℕ := ⌊threshold ρ δ⌋₊ + 1
def scaled (k : ℕ) : Schedule := ⟨1000 * k, 100000 * k⟩

theorem scaled_fits {ρ δ : ℝ} (hr : ρ < 1) (hd : 0 < δ) :
    Fits (scaled (chooseK ρ δ)) ρ δ := by
  let k := chooseK ρ δ
  have hk : 0 < k := Nat.succ_pos _
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  have h : threshold ρ δ < k := by
    simpa [k, chooseK] using Nat.lt_floor_add_one (threshold ρ δ)
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp h
  change Fits (scaled k) ρ δ
  constructor
  · simp only [scaled]; omega
  · simp only [scaled]; omega
  · simp only [scaled]; omega
  · have hh := (div_lt_iff₀ (by positivity : 0 < 1000 * δ)).mp h₁
    unfold theta scaled
    push_cast
    apply (div_lt_iff₀ (by positivity : (0:ℝ) < 1000 * k)).mpr
    nlinarith
  · have hy := sub_pos.mpr hr
    have hh := (div_lt_iff₀ (by positivity : 0 < 100000 * (1 - ρ))).mp h₂
    unfold gamma scaled
    push_cast
    rw [← lt_sub_iff_add_lt', ← mul_div_assoc, mul_one]
    apply (div_lt_iff₀ (by positivity : (0:ℝ) < 100000 * k)).mpr
    nlinarith

theorem scaled_alpha (k : ℕ) :
    alpha (scaled k) = 1 / (1000000000000000 * (k : ℝ)) := by
  unfold alpha beta gamma scaled
  push_cast
  ring

theorem scaled_guarantee {ρ δ : ℝ} (hr : ρ < 1) (hd : 0 < δ) :
    Margins (scaled (chooseK ρ δ)) ρ δ ∧
    1 / (2000000000000000 * max 1 (threshold ρ δ)) ≤
      alpha (scaled (chooseK ρ δ)) := by
  refine ⟨(scaled_fits hr hd).margins, ?_⟩
  have ha : 0 ≤ threshold ρ δ :=
    le_trans (by positivity : (0 : ℝ) ≤ 1 / (1000 * δ)) (le_max_left ..)
  have h : (chooseK ρ δ : ℝ) ≤ 2 * max 1 (threshold ρ δ) := by
    unfold chooseK
    push_cast
    linarith [Nat.floor_le ha, le_max_left (1:ℝ) (threshold ρ δ),
      le_max_right (1:ℝ) (threshold ρ δ)]
  have hp : (0:ℝ) < chooseK ρ δ := by
    exact_mod_cast (Nat.succ_pos ⌊threshold ρ δ⌋₊)
  rw [scaled_alpha]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)


theorem scaled_budget {ρ δ : ℝ} (hr : ρ < 1) (hd : 0 < δ) (g r u : Cost)
    (hg : HasRate g 0) (hrep : HasRate r 0) (hu : HasRate u 0) :
    let c := scaled (chooseK ρ δ)
    HasRate (withSpace (totalCost c g r u)) (1-alpha c) := by
  have h := scaled_fits hr hd
  exact (h.cost_rate hg hrep hu).space (sub_nonneg.mpr h.alpha_lt_one.le)
theorem linear_gap {ρ δ : ℝ} (hr : ρ < 1) (hd : 0 < δ) :
    let c := scaled (chooseK ρ δ)
    Margins c ρ δ ∧
      min 1 (min (1 - ρ) δ) / 2000000000000000 ≤ alpha c := by
  let s : ℝ := min 1 (min (1 - ρ) δ)
  have hs : 0 < s := lt_min zero_lt_one (lt_min (sub_pos.mpr hr) hd)
  have hs1 : s ≤ 1 := min_le_left ..
  have hs2 : s ≤ 1 - ρ := (min_le_right ..).trans (min_le_left ..)
  have hs3 : s ≤ δ := (min_le_right ..).trans (min_le_right ..)
  have e : max 1 (threshold ρ δ) ≤ 1 / s := by
    refine max_le ((le_div_iff₀ hs).mpr (by linarith)) (max_le ?_ ?_)
    · apply (div_le_div_iff₀ (by positivity : 0 < 1000 * δ) hs).mpr
      linarith
    · have hy := sub_pos.mpr hr
      apply (div_le_div_iff₀ (by positivity : 0 < 100000 * (1 - ρ)) hs).mpr
      linarith
  obtain ⟨m, b⟩ := scaled_guarantee hr hd
  refine ⟨m, le_trans ?_ b⟩
  change s / 2000000000000000 ≤ _
  rw [div_le_div_iff₀ (by norm_num : (0:ℝ) < 2000000000000000) (by positivity)]
  have h := (le_div_iff₀ hs).mp e
  nlinarith

theorem gfh_fits : Fits paper (7314/10000) (17/10000) := by
  constructor <;> norm_num [paper,theta,gamma]
theorem slack_fits : Fits paper (3/4) (17/10000) := by
  constructor <;> norm_num [paper,theta,gamma]

end CVPRelease.Schedule
