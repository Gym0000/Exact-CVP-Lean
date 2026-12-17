import GDD.Prob.Product
import GDD.Prob.Kernel
import ExactCVP.ReleaseLeafTVGaussian

/-!
# Leaf sampling in total variation

* `leafLaw` starts with real functions and the atom formula of a normalized
  reverse sampler. It constructs both probability laws and gives the bound
  `ε + τ`. Even summability of the joint mass follows from these inputs.
* `ReverseLaw.disintegrate`, `ReverseLaw.ideal_fst`, and
  `ReverseLaw.conditional_mass` identify the exact full-target laws.
* `TableGuarantee.tvDist_leaf_le` and `TableGuarantee.tvDist_iid_le` include
  approximate suffix and conditional sampling and an arbitrary deterministic lift.
* `tvDist_shared_leaf_le` and `tvDist_shared_gpv_le` draw one table state
  for the entire batch and charge the probability of failure only once.

All sums are real infinite sums over discrete types. No finite support
hypothesis is needed on the ideal distribution.
-/

noncomputable section

namespace CVPRelease.LeafTV

open GDD.Prob GDD.Sampling GDD.Lattice

variable {P Z Y Θ : Type*}

/-- A positive suffix weight and a supported draw there force the common
scale to be positive. This uses only the sign of the joint mass. -/
theorem scale_pos_of_mass (w : P → ℝ) (f G : P → Z → ℝ) (draw : P → PMF Z)
    {D ε : ℝ} (hw : 0 < ∑' p, w p) (hjoint : ∀ p z, 0 ≤ w p * f p z)
    (hε : 0 ≤ ε) (hu : ∀ p z, G p z ≤ D * (1 + ε))
    (hm : ∀ p z, (draw p z).toReal = f p z / G p z) : 0 < D := by
  obtain ⟨p, hp⟩ : ∃ p, 0 < w p := by
    by_contra! hn
    exact hw.not_ge (tsum_nonpos hn)
  obtain ⟨z, hz⟩ := (draw p).support_nonempty
  have hq := ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hz) ((draw p).apply_ne_top z)
  rw [hm p z] at hq
  have hf : 0 ≤ f p z := nonneg_of_mul_nonneg_right (hjoint p z) hp
  by_contra! hD
  have hg : G p z ≤ 0 := (hu p z).trans
    (mul_nonpos_of_nonpos_of_nonneg hD (by linarith only [hε]))
  exact hq.not_ge (div_nonpos_of_nonneg_of_nonpos hf hg)

/-- Even a zero-weight suffix has a supported reverse atom. Consequently
nonnegativity of the product forces nonnegativity of every suffix weight. -/
theorem ReverseLaw.weights_nonneg (R : ReverseLaw P Z) (w : P → ℝ)
    (hjoint : ∀ p z, 0 ≤ w p * R.f p z) (p : P) : 0 ≤ w p := by
  obtain ⟨z, hz⟩ := (R.draw p).support_nonempty
  have hq := ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hz) ((R.draw p).apply_ne_top z)
  have hf : 0 < R.f p z := by
    rw [R.factor p z]
    exact mul_pos hq (R.G_pos p z)
  exact nonneg_of_mul_nonneg_left (hjoint p z) hf

/-- Direct real-mass statement. The finite table must retain positive weight.
There are no assumptions on fiber totals, conditional ideal laws, or the
support of the full target. The omitted fraction is computed from `w` alone. -/
theorem leafLaw (w : P → ℝ) (f G : P → Z → ℝ) (draw : P → PMF Z)
    (S : Finset P) {D ε τ : ℝ}
    (hw : 0 < ∑' p, w p) (hjoint : ∀ p z, 0 ≤ w p * f p z)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 4)
    (hb : ∀ p z, D * (1 - ε) ≤ G p z ∧ G p z ≤ D * (1 + ε))
    (hm : ∀ p z, (draw p z).toReal = f p z / G p z)
    (hS : 0 < ∑ p ∈ S, w p)
    (htail : (∑' p, (S : Set P)ᶜ.indicator w p) / (∑' p, w p) ≤ τ) :
    let m : P × Z → ℝ := fun x => w x.1 * f x.1 x.2
    Summable m ∧ 0 < (∑' x, m x) ∧
    (∀ p, Summable (f p) ∧ D * (1 - ε) ≤ ∑' z, f p z ∧ (∑' z, f p z) ≤ D * (1 + ε)) ∧
    ∃ (table : PMF P) (target : PMF (P × Z)),
      (∀ p, (table p).toReal = (S : Set P).indicator w p / ∑ q ∈ S, w q) ∧
      (∀ p z, (target (p, z)).toReal = w p * f p z / ∑' x, m x) ∧
      tvDist (joint table draw) target ≤ ε + τ := by
  have hD := scale_pos_of_mass w f G draw hw hjoint hε (fun p z => (hb p z).2) hm
  let R : ReverseLaw P Z := ⟨draw, f, G, D, ε, hD, hε, hε', hb, hm⟩
  let W : Weights P := ⟨w, R.weights_nonneg w hjoint, hw⟩
  exact ⟨R.ideal_summable W, R.total_pos W, fun p => ⟨R.fiber_summable p, R.fiber_bounds p⟩,
    (W.table S hS).pmf, R.ideal W, W.table_mass S hS, R.ideal_mass W,
    R.tvDist_table_le_of_omitted W S hS htail⟩

/-- The unconditional batch mass is a mixture of products. The state index
is shared by every factor of the product. -/
theorem sharedBatch_mass (env : PMF Θ) (draw : Θ → PMF Y) (T : ℕ) (xs : List Y) :
    (sharedBatch env draw T xs).toReal = ∑' s, (env s).toReal *
      (if xs.length = T then (xs.map fun x => (draw s x).toReal).prod else 0) := by
  simp only [sharedBatch, bind_apply_toReal, iidList_apply_toReal]

theorem sharedBatch_zero (env : PMF Θ) (draw : Θ → PMF Y) :
    sharedBatch env draw 0 = PMF.pure [] := by
  simp only [sharedBatch, iidList_zero, PMF.bind_const]

/-- Concrete Gaussian batch theorem. Scalar TV errors are uniform over
histories for each retained positive-weight suffix of each good table.
The failure law and the good table distribution can be arbitrary. -/
theorem tvDist_shared_gpv_le {n N : ℕ} (B : Basis n) {s : ℝ} (hs : 0 < s)
    (shift : P → E n) {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 4)
    (hN : 0 < N) (hbudget : (n : ℝ) * (1 / (3 * (N : ℝ))) ≤ ε / 2)
    (hwide : gsMax B * scalarWidthThreshold N ≤ s)
    (W : Weights P) (env : PMF Θ) (good : Set Θ) (S : Θ → Finset P)
    (μ : Θ → PMF P) (r : Θ → P → Fin n → (Fin n → ℤ) → PMF ℤ)
    (lift : P × (Fin n → ℤ) → Y) (T : ℕ) {τ δ ρ : ℝ} (η : Fin n → ℝ)
    (hfail : eventProb env goodᶜ ≤ ρ) (he : 0 ≤ ε + τ + δ + ∑ i, η i)
    (h : ∀ t ∈ env.support, t ∈ good →
      ∃ hS : 0 < ∑ p ∈ S t, W.w p, W.omitted (S t) ≤ τ ∧
        tvDist (μ t) (W.table (S t) hS).pmf ≤ δ ∧
        ∀ p ∈ (W.table (S t) hS).pmf.support, ∀ i z,
          tvDist (r t p i z) (scalarPMF (gsWidth_pos B hs i) (gsCenter B (shift p) i z)) ≤ η i) :
    tvDist (sharedBatch env (fun t => leaf (μ t) (fun p => reversePMF 0 n (r t p)) lift) T)
      (iidList (((wideGPV B hs shift ε hε hε' hN hbudget hwide).ideal W).map lift) T) ≤
        ρ + (T : ℝ) * (ε + τ + δ + ∑ i, η i) := by
  apply tvDist_shared_leaf_le W (wideGPV B hs shift ε hε hε' hN hbudget hwide)
    env good S μ (fun t p => reversePMF 0 n (r t p)) lift T hfail he
  intro t ht hg
  obtain ⟨hS, htail, hfirst, hstep⟩ := h t ht hg
  exact wideGPV_tableGuarantee B hs shift hε hε' hN hbudget hwide
    hS htail hfirst (r t) η hstep

end CVPRelease.LeafTV
