import ExactCVP.ReleaseLeafTVIdeal

/-!
# Finite-table draws and batches

The per-leaf budget is the sum of normalizer variation, the omitted suffix
fraction, first-stage error, and reverse-kernel error. The random table state
is drawn outside the repetition of leaves.
-/

noncomputable section

namespace CVPRelease.LeafTV

open GDD.Prob

variable {P Z Y Θ : Type*}

namespace ReverseLaw

variable (R : ReverseLaw P Z) (W : Weights P) (S : Finset P) (hS : 0 < ∑ p ∈ S, W.w p)

/-- Exact table sampling followed by the normalized reverse draw. -/
def tableLaw : PMF (P × Z) := joint (W.table S hS).pmf R.draw

theorem tableLaw_mass (p : P) (z : Z) :
    (R.tableLaw W S hS (p, z)).toReal =
      ((S : Set P).indicator W.w p / ∑ q ∈ S, W.w q) * (R.f p z / R.G p z) := by
  rw [tableLaw, joint_mass, W.table_mass, R.mass]

/-- Exact loss relative to the untruncated reverse sampler. -/
theorem tvDist_truncate_eq :
    tvDist (R.tableLaw W S hS) (joint W.pmf R.draw) = W.omitted S := by
  rw [tableLaw, tvDist_joint_eq, W.tvDist_table_eq]

/-- Only the original suffix mass is needed to account for truncation. -/
theorem tvDist_table_le :
    tvDist (R.tableLaw W S hS) (R.ideal W) ≤ R.ε + W.omitted S := by
  refine (tvDist_triangle _ (joint W.pmf R.draw) _).trans ?_
  rw [R.tvDist_truncate_eq, add_comm]
  exact add_le_add_left (R.tvDist_full_le W) _

theorem tvDist_table_le_of_omitted {τ : ℝ} (htail : W.omitted S ≤ τ) :
    tvDist (R.tableLaw W S hS) (R.ideal W) ≤ R.ε + τ :=
  (R.tvDist_table_le W S hS).trans (by gcongr)

/-- At zero normalizer error the only TV loss is the exact omitted fraction. -/
theorem tvDist_table_eq_of_zero (hzero : R.ε = 0) :
    tvDist (R.tableLaw W S hS) (R.ideal W) = W.omitted S := by
  refine le_antisymm (by simpa only [hzero, zero_add] using R.tvDist_table_le W S hS) ?_
  have h := tvDist_triangle (R.tableLaw W S hS) (R.ideal W) (joint W.pmf R.draw)
  rw [R.tvDist_truncate_eq, tvDist_comm (R.ideal W)] at h
  linarith only [h, R.tvDist_full_le W, hzero]

/-- A tail budget strictly below one supplies table positivity automatically. -/
theorem tvDist_table_of_tail {τ : ℝ} (htail : W.omitted S ≤ τ) (hτ : τ < 1) :
    tvDist (R.tableLaw W S (W.table_pos_of_omitted_lt_one S (htail.trans_lt hτ)))
      (R.ideal W) ≤ R.ε + τ :=
  R.tvDist_table_le_of_omitted W S _ htail

end ReverseLaw

/-- Implement both stages and return the deterministic lift of the pair.
The lift need not be injective. -/
def leaf (μ : PMF P) (K : P → PMF Z) (lift : P × Z → Y) : PMF Y :=
  μ.bind fun p => (K p).map fun z => lift (p, z)

theorem leaf_eq_map (μ : PMF P) (K : P → PMF Z) (lift : P × Z → Y) :
    leaf μ K lift = (joint μ K).map lift := by
  simp only [leaf, joint, PMF.map_bind, PMF.map_comp, Function.comp_def]

/-- Conditions on one correct table. Only positive reference atoms need a
kernel guarantee. The actual sampler may put mass outside the table. -/
structure TableGuarantee (W : Weights P) (R : ReverseLaw P Z) (S : Finset P)
    (μ : PMF P) (K : P → PMF Z) (τ δ η : ℝ) : Prop where
  pos : 0 < ∑ p ∈ S, W.w p
  omitted_le : W.omitted S ≤ τ
  first_le : tvDist μ (W.table S pos).pmf ≤ δ
  reverse_le : ∀ p ∈ (W.table S pos).pmf.support, tvDist (K p) (R.draw p) ≤ η

namespace TableGuarantee

variable {W : Weights P} {R : ReverseLaw P Z} {S : Finset P}
  {μ : PMF P} {K : P → PMF Z} {τ δ η : ℝ}

/-- Convenient input form using a bound on every retained suffix. -/
theorem of_mem (hS : 0 < ∑ p ∈ S, W.w p) (htail : W.omitted S ≤ τ)
    (hfirst : tvDist μ (W.table S hS).pmf ≤ δ)
    (hsecond : ∀ p ∈ S, tvDist (K p) (R.draw p) ≤ η) :
    TableGuarantee W R S μ K τ δ η :=
  ⟨hS, htail, hfirst, fun p hp => hsecond p (W.table_mem S hS hp)⟩

theorem tvDist_stages_le (h : TableGuarantee W R S μ K τ δ η) :
    tvDist (joint μ K) (R.tableLaw W S h.pos) ≤ δ + η :=
  (tvDist_joint_le_add μ _ K R.draw h.reverse_le).trans (by gcongr; exact h.first_le)

theorem tvDist_joint_le (h : TableGuarantee W R S μ K τ δ η) :
    tvDist (joint μ K) (R.ideal W) ≤ R.ε + τ + δ + η := by
  refine (tvDist_triangle _ (R.tableLaw W S h.pos) _).trans ?_
  linarith only [h.tvDist_stages_le, R.tvDist_table_le_of_omitted W S h.pos h.omitted_le]

theorem tvDist_leaf_le (h : TableGuarantee W R S μ K τ δ η) (lift : P × Z → Y) :
    tvDist (leaf μ K lift) ((R.ideal W).map lift) ≤ R.ε + τ + δ + η := by
  rw [leaf_eq_map]
  exact (tvDist_map_le _ _ _).trans h.tvDist_joint_le

/-- Independent draws with a single fixed correct table, including the empty batch. -/
theorem tvDist_iid_le (h : TableGuarantee W R S μ K τ δ η) (lift : P × Z → Y) (T : ℕ) :
    tvDist (iidList (leaf μ K lift) T) (iidList ((R.ideal W).map lift) T) ≤
      (T : ℝ) * (R.ε + τ + δ + η) :=
  (tvDist_iidList_le _ _ T).trans
    (mul_le_mul_of_nonneg_left (h.tvDist_leaf_le lift) (Nat.cast_nonneg T))

end TableGuarantee

/-- Sample one state, then draw the entire list conditionally on that state. -/
def sharedBatch (env : PMF Θ) (draw : Θ → PMF Y) (T : ℕ) : PMF (List Y) :=
  env.bind fun s => iidList (draw s) T

/-- Only good supported states have to produce conditionally independent
samples. On a bad state the output can even be an arbitrary list law. -/
theorem tvDist_batch_of_good (env : PMF Θ) (good : Set Θ) (batch : Θ → PMF (List Y))
    (target : PMF Y) (T : ℕ) {e : ℝ} (he : 0 ≤ e)
    (h : ∀ s ∈ env.support, s ∈ good →
      ∃ μ : PMF Y, batch s = iidList μ T ∧ tvDist μ target ≤ e) :
    tvDist (env.bind batch) (iidList target T) ≤ eventProb env goodᶜ + (T : ℝ) * e := by
  have hb : 0 ≤ (T : ℝ) * e := mul_nonneg (Nat.cast_nonneg T) he
  have hgood (s : Θ) (hs : s ∈ env.support) (hg : s ∈ good) :
      tvDist (batch s) (iidList target T) ≤ (T : ℝ) * e := by
    obtain ⟨μ, hbatch, htv⟩ := h s hs hg
    rw [hbatch]
    exact (tvDist_iidList_le _ _ T).trans (mul_le_mul_of_nonneg_left htv (Nat.cast_nonneg T))
  simpa only [PMF.bind_const] using
    tvDist_bind_le_of_good env batch (fun _ => iidList target T) good hb hgood

/-- The uniform single-draw bound is applied inside the mixture. No
independence is required after averaging over the shared state. -/
theorem tvDist_sharedBatch_le (env : PMF Θ) (good : Set Θ) (draw : Θ → PMF Y)
    (target : PMF Y) (T : ℕ) {e : ℝ} (he : 0 ≤ e)
    (h : ∀ s ∈ env.support, s ∈ good → tvDist (draw s) target ≤ e) :
    tvDist (sharedBatch env draw T) (iidList target T) ≤ eventProb env goodᶜ + (T : ℝ) * e :=
  tvDist_batch_of_good env good _ target T he fun s hs hg => ⟨draw s, rfl, h s hs hg⟩

/-- The table, its approximate suffix law, and its reverse implementation
can all vary with the shared state. Failure of table construction is paid once. -/
theorem tvDist_shared_leaf_le (W : Weights P) (R : ReverseLaw P Z)
    (env : PMF Θ) (good : Set Θ) (S : Θ → Finset P)
    (μ : Θ → PMF P) (K : Θ → P → PMF Z) (lift : P × Z → Y) (T : ℕ)
    {τ δ η ρ : ℝ} (hfail : eventProb env goodᶜ ≤ ρ) (he : 0 ≤ R.ε + τ + δ + η)
    (h : ∀ s ∈ env.support, s ∈ good → TableGuarantee W R (S s) (μ s) (K s) τ δ η) :
    tvDist (sharedBatch env (fun s => leaf (μ s) (K s) lift) T)
      (iidList ((R.ideal W).map lift) T) ≤ ρ + (T : ℝ) * (R.ε + τ + δ + η) := by
  refine (tvDist_sharedBatch_le env good _ _ T he ?_).trans (by gcongr)
  exact fun s hs hg => (h s hs hg).tvDist_leaf_le lift

end CVPRelease.LeafTV
