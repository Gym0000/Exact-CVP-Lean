import GDD.Prob.Product
import GDD.Prob.Kernel

/-!
# Real weights, finite tables, and paired draws

The sums are over arbitrary discrete types. In particular the full law can have
infinite support. The only finite set below is the retained table.
-/

noncomputable section

namespace CVPRelease.LeafTV

open GDD.Prob

variable {P Z : Type*}

/-- Unnormalized real weights. Positivity of the real infinite sum entails summability. -/
structure Weights (P : Type*) where
  w : P → ℝ
  nonneg : ∀ p, 0 ≤ w p
  total_pos : 0 < ∑' p, w p

namespace Weights

variable (W : Weights P)

theorem summable : Summable W.w := by
  by_contra h
  exact W.total_pos.ne' (tsum_eq_zero_of_not_summable h)

/-- Normalize on the entire type. -/
def pmf : PMF P :=
  pmfOfReal (fun p => W.w p / ∑' q, W.w q)
    (fun p => div_nonneg (W.nonneg p) W.total_pos.le)
    (by simpa only [div_self W.total_pos.ne'] using
      W.summable.hasSum.div_const (∑' q, W.w q))

theorem mass (p : P) : (W.pmf p).toReal = W.w p / ∑' q, W.w q := by
  rw [pmf, pmfOfReal_apply_toReal]

/-- Real probability of a set, expressed before normalization. -/
theorem event_eq (E : Set P) :
    eventProb W.pmf E = (∑' p, E.indicator W.w p) / ∑' p, W.w p := by
  rw [eventProb_eq_tsum, ← tsum_div_const]
  refine tsum_congr fun p => ?_
  by_cases hp : p ∈ E <;> simp [hp, W.mass]

variable (S : Finset P)

theorem table_total :
    (∑' p, (S : Set P).indicator W.w p) = ∑ p ∈ S, W.w p := by
  rw [tsum_eq_sum (s := S) (fun p hp => Set.indicator_of_notMem hp _)]
  exact Finset.sum_congr rfl fun p hp => Set.indicator_of_mem hp _

/-- The omitted fraction is measured with the original suffix weights. -/
def omitted : ℝ := (∑' p, (S : Set P)ᶜ.indicator W.w p) / ∑' p, W.w p

theorem omitted_eq_event : W.omitted S = eventProb W.pmf (S : Set P)ᶜ :=
  (W.event_eq _).symm

theorem omitted_eq : W.omitted S = 1 - (∑ p ∈ S, W.w p) / ∑' p, W.w p := by
  rw [W.omitted_eq_event, eventProb_compl, W.event_eq, W.table_total]

theorem omitted_nonneg : 0 ≤ W.omitted S := by
  rw [W.omitted_eq_event]
  exact eventProb_nonneg _ _

theorem table_pos_of_omitted_lt_one (h : W.omitted S < 1) : 0 < ∑ p ∈ S, W.w p := by
  rw [W.omitted_eq] at h
  have hpos : 0 < (∑ p ∈ S, W.w p) / ∑' p, W.w p := by linarith
  simpa only [zero_mul] using (lt_div_iff₀ W.total_pos).mp hpos

variable (hS : 0 < ∑ p ∈ S, W.w p)

/-- Restrict the weights before normalizing. The output type stays unchanged. -/
def table : Weights P where
  w := (S : Set P).indicator W.w
  nonneg := Set.indicator_nonneg (fun p _ => W.nonneg p)
  total_pos := (W.table_total S).symm ▸ hS

theorem table_mass (p : P) :
    ((W.table S hS).pmf p).toReal = (S : Set P).indicator W.w p / ∑ q ∈ S, W.w q := by
  rw [mass]
  exact congrArg ((S : Set P).indicator W.w p / ·) (W.table_total S)

theorem table_mem {p : P} (hp : p ∈ (W.table S hS).pmf.support) : p ∈ S := by
  by_contra h
  have hpos := ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hp)
    ((W.table S hS).pmf.apply_ne_top p)
  rw [W.table_mass, Set.indicator_of_notMem h, zero_div] at hpos
  exact lt_irrefl _ hpos

/-- Removing the omitted suffixes and renormalizing costs exactly their mass. -/
theorem tvDist_table_eq : tvDist (W.table S hS).pmf W.pmf = W.omitted S := by
  rw [tvDist_comm, tvDist_eq_tsum_posDiff, W.omitted_eq_event, eventProb_eq_tsum]
  refine tsum_congr fun p => ?_
  rw [W.table_mass]
  by_cases hp : p ∈ S
  · rw [Set.indicator_of_mem hp, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hp),
      W.mass, max_eq_right]
    exact sub_nonpos.mpr (div_le_div_of_nonneg_left (W.nonneg p) hS
      (W.summable.sum_le_tsum S (fun q _ => W.nonneg q)))
  · rw [Set.indicator_of_notMem hp, Set.indicator_of_mem (Set.mem_compl hp),
      zero_div, sub_zero, max_eq_left ENNReal.toReal_nonneg]

end Weights

/-- Draw the suffix, then draw in its fiber, retaining both coordinates. -/
def joint (μ : PMF P) (K : P → PMF Z) : PMF (P × Z) :=
  μ.bind fun p => (K p).map (Prod.mk p)

theorem joint_mass (μ : PMF P) (K : P → PMF Z) (p : P) (z : Z) :
    (joint μ K (p, z)).toReal = (μ p).toReal * (K p z).toReal := by
  classical
  rw [joint, bind_apply_toReal, tsum_eq_single p]
  · rw [map_apply_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
  · intro q hq
    simp [PMF.map_apply, Ne.symm hq]

theorem joint_fst (μ : PMF P) (K : P → PMF Z) : (joint μ K).map Prod.fst = μ := by
  rw [joint, PMF.map_bind]
  have h (p : P) : ((K p).map (Prod.mk p)).map Prod.fst = PMF.pure p := by
    rw [PMF.map_comp]
    exact PMF.map_const (K p) p
  simp_rw [h]
  exact μ.bind_pure

/-- A kernel change only needs a guarantee on the reference suffix support. -/
theorem tvDist_joint_le_add (μ ν : PMF P) (K L : P → PMF Z) {δ : ℝ}
    (h : ∀ p ∈ ν.support, tvDist (K p) (L p) ≤ δ) :
    tvDist (joint μ K) (joint ν L) ≤ tvDist μ ν + δ :=
  tvDist_bind_le_add μ ν _ _ fun p hp => (tvDist_map_le _ _ (Prod.mk p)).trans (h p hp)

theorem tvDist_joint_eq (μ ν : PMF P) (K : P → PMF Z) :
    tvDist (joint μ K) (joint ν K) = tvDist μ ν := by
  refine le_antisymm (tvDist_bind_le μ ν _) ?_
  simpa only [joint_fst] using tvDist_map_le (joint μ K) (joint ν K) Prod.fst

end CVPRelease.LeafTV
