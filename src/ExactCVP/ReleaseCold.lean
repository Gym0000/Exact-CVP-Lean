import ExactCVP.ReleaseLists
import CVP.ResidentList
import GDD.Sampling.ScalarBudget

/-!
# A conditional list-to-CVP branch using an actual move distribution

The remaining oracle-like datum is an explicitly budgeted hypothesis on
the supplied leaf generator after table construction. Selection observes
the checked preloaded RAM scan. This file does not identify a whole caller.
-/
noncomputable section
namespace CVPRelease.Cold
open CVP CVP.FixedMoves CVP.ListCard CVP.ParityMass CVP.IntegerAveraging
open GDD.Prob CVPBase.Distance

variable {α β : Type}

/-- The preprocessing state can reuse the entire movement list. -/
def extend (μ : PMF α) (K : α → PMF β) : PMF (α × β) :=
  μ.bind fun a => (K a).map (Prod.mk a)

theorem extend_fst (μ : PMF α) (K : α → PMF β) :
    (extend μ K).map Prod.fst = μ := by
  rw [extend, PMF.map_bind]
  trans μ.bind PMF.pure
  · apply congrArg (PMF.bind μ)
    funext a
    rw [PMF.map_comp]
    exact PMF.map_const ..
  · exact PMF.bind_pure μ

theorem extend_bad (μ : PMF α) (K : α → PMF β) (bad : Set (α × β)) {ε : ℝ}
    (h : ∀ a ∈ μ.support, eventProb (K a) (Prod.mk a ⁻¹' bad) ≤ ε) :
    eventProb (extend μ K) bad ≤ ε := by
  rw [extend, eventProb_bind]
  apply tsum_weighted_le_of_support μ
    (summable_weighted _ (fun a => eventProb_nonneg ((K a).map (Prod.mk a)) bad)
      (fun a => eventProb_le_one _ _))
  intro a ha
  rw [eventProb_map]
  exact h a ha

variable {n p d m B a k w r : ℕ} {A : Spec.Basis p n} {t : Fin p → ℚ} {q : ℚ}
    {S : FasterSVP.RAM.Program} {ρ : ℝ} {Θ : Type}

def select (A : Spec.Basis p n) (t : Fin p → ℚ) (μ : PMF (List (Vec n))) :=
  (μ.map (Prod.mk (0:Vec n))).bind (CVPBase.Selection.observe (key A t) 30)

theorem select_success {δ : ℚ} (μ : PMF (List (Vec n))) :
    eventProb μ {ys | Lists.Good A t δ d a ys} ≤
      eventProb (select A t μ) {o | ∃ z, o = some z ∧ Spec.Nearest A t z} := by
  have eq := Candidates.observed_success A t (μ.map (Prod.mk (0:Vec n))) 30 (by decide)
  change eventProb μ _ ≤ ((select A t μ).toOuterMeasure
    {o | ∃ z, o = some z ∧ Candidates.Closest A t z}).toReal
  rw [select, eq, PMF.toOuterMeasure_map_apply]
  apply eventProb_mono
  intro ys hy
  obtain ⟨z,hz,near⟩ := hy.2.2.2.2.2.2
  exact ⟨z, List.mem_cons_of_mem _ hz, near⟩

/-- The caller selects the public radius and schedule. Table construction
uses its own conditional randomness. No movement oracle or Gaussian mass
oracle is used by the list filter. -/
theorem solve (hS : Spec.ExactSVP S ρ) (hA : LinearIndependent ℚ A.col)
    (order : Fin n ≃ Fin (15*d) ⊕ Fin m) (hq : 0 < q)
    (hk : 3 ≤ k) (hw : (2*(k+1)+1)*(k+1)+4 ≤ w) (hd : 8*(k+1+1) ≤ d)
    (hn : 132*d ≤ n) (width : Grid.Admissible (groupOf A) d (Real.sqrt (q:ℝ)))
    (mass : ratio (groupOf A) (origin t) (Real.sqrt (q:ℝ)) ≤ (2:ℝ)^a)
    (room : 4*n*Real.sqrt (q:ℝ) ≤ (2:ℝ)^r)
    (K : List (Vec n) → PMF Θ)
    (sampler : List (Vec n) × Θ → Front.Sampler d m n B)
    (bad : Set (List (Vec n) × Θ))
    (failure : ∀ us ∈ (Moves.sample A hS r d 4).support,
      eventProb (K us) (Prod.mk us ⁻¹' bad) ≤ 1/16)
    (prec : ∀ θ ∈ (extend (Moves.sample A hS r d 4) K).support, θ ∉ bad →
      Front.Precise (Front.layout hA order) (Front.coordinates hA) (Front.target t)
        (sampler θ) width.1 k w) :
    let μ := Lists.build A t q 0 (extend (Moves.sample A hS r d 4) K) Prod.fst
      order sampler k a w (32*(n+6))
    (∀ ys ∈ μ.support, ys.length ≤ 2^(a+18*d)) ∧
      2/3 ≤ eventProb (select A t μ) {o | ∃ z, o = some z ∧ Spec.Nearest A t z} := by
  intro μ
  have tol : Real.pi / Real.log 2 * ((0:ℚ):ℝ) ≤ d*(q:ℝ) := by
    rw [Rat.cast_zero,mul_zero]
    positivity
  have cost : 32*(min n (a+18*d)+6) ≤ 32*(n+6) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (min_le_left ..) _)
  obtain ⟨len,ok⟩ := Lists.build_from_svp A t q 0 (extend (Moves.sample A hS r d 4) K)
    Prod.fst order sampler hS hA hq le_rfl tol cost hk hw hd hn width mass room
    (extend_fst _ _) bad prec
  have he := extend_bad _ K bad failure
  have exp := GDD.Sampling.exp_neg_nat_le_half_pow 6
  refine ⟨len, le_trans ?_ (ok.trans (select_success μ))⟩
  norm_num at exp ⊢
  linarith

end CVPRelease.Cold
