import ExactCVP.ReleaseFront
import ExactCVP.ReleaseMoves
import CVP.ListBridge

/-!
# Original-lattice list construction, conditioned only on the leaf setup

The table environment may depend on the move list. The fresh tree bits
are drawn after both have been fixed. The full collection of roots is
kept, including coincident occurrences, until correction and parity trimming.
-/
noncomputable section
namespace CVPRelease.Lists
open CVP CVP.ListCard CVP.FixedMoves CVP.NearTable CVP.MoveGeometry CVP.ParityMass
open CVP.IntegerAveraging CVP.Parameters CVP.Sumset GDD.Prob
open scoped Classical

/-- One bad-history charge for any number of operations within the kernel. -/
theorem charge_bad {α β : Type*} (μ : PMF α) (K : α → PMF β) (bad : Set α) (fail : Set β)
    {ε : ℝ} (he : 0 ≤ ε) (step : ∀ x ∈ μ.support, x ∉ bad → eventProb (K x) fail ≤ ε) :
    eventProb (μ.bind K) fail ≤ eventProb μ bad + ε := by
  have lower := summable_weighted μ (fun x => eventProb_nonneg (K x) fail)
    (fun x => eventProb_le_one (K x) fail)
  have right := (summable_mass μ).mul_right ε
  have left : Summable (bad.indicator fun x => (μ x).toReal) := (summable_mass μ).indicator bad
  rw [eventProb_bind, eventProb_eq_tsum]
  conv_rhs => rhs; rw [← one_mul ε, ← tsum_mass μ, ← tsum_mul_right]
  rw [← left.tsum_add right]
  refine lower.tsum_le_tsum (fun x => ?_) (left.add right)
  by_cases h : x ∈ bad
  · rw [Set.indicator_of_mem h]
    exact (mul_le_of_le_one_right ENNReal.toReal_nonneg (eventProb_le_one _ _)).trans
      (le_add_of_nonneg_right (mul_nonneg ENNReal.toReal_nonneg he))
  · rw [Set.indicator_of_notMem h, zero_add]
    by_cases hx : x ∈ μ.support
    · exact mul_le_mul_of_nonneg_left (step x hx h) ENNReal.toReal_nonneg
    · simp [(μ.apply_eq_zero_iff x).2 hx]

variable {p n d a m k w R B u J : ℕ} (A : Spec.Basis p n) (t : Fin p → ℚ)
    (q δ : ℚ)

def budget (a d : ℕ) := 2^(a+18*d)

def checked (a d : ℕ) (xs : List (Vec n)) : List (Vec n) :=
  if xs.length ≤ budget a d then xs else []

def finish (d a : ℕ) (us xs : List (Vec n)) :=
  checked a d (NearTable.output A t us xs (NetDepth.steps A d q + 1) δ)

theorem finish_length (d a : ℕ) (us xs : List (Vec n)) :
    (finish A t q δ d a us xs).length ≤ budget a d := by
  rw [finish,checked]
  split
  · assumption
  · exact Nat.zero_le _

/-- The exported search interface. In particular it includes a witness in the
original coefficient system, not just an equality of minimum values. -/
def Good (d a : ℕ) (xs : List (Vec n)) : Prop :=
  let U := residuals A t xs
  xs.length ≤ budget a d ∧ U.card = xs.length ∧ U.Nonempty ∧
    ParityTable (groupOf A) (origin t) U ∧
    ContainsNear (groupOf A) (origin t) δ U ∧
    (∀ y ∈ U, Cell (lattice A) 3 y) ∧
    ∃ z ∈ xs, Spec.Nearest A t z

theorem finish_good (hA : LinearIndependent ℚ A.col) (hq : 0 < q) (hδ : 0 ≤ δ)
    (tol : (Real.pi / Real.log 2) * (δ:ℝ) ≤ d*(q:ℝ))
    (width : Grid.Admissible (groupOf A) d (Real.sqrt (q:ℝ)))
    (mass : ratio (groupOf A) (origin t) (Real.sqrt (q:ℝ)) ≤ (2:ℝ)^a)
    {us xs : List (Vec n)} (net : NetDepth.Covered A d q us)
    (ready : Front.Ready A t q δ d xs) (correct : Front.Correct A t q δ d a xs) :
    Good A t δ d a (finish A t q δ d a us xs) := by
  obtain ⟨len, _, closest, _⟩ := correct us net
  obtain ⟨card, _, nonempty, parity, near, cell⟩ :=
    ListCard.search_input (b:=(a:ℝ)) hA hq net ready hδ tol width.2.2 (by simpa only [Real.rpow_natCast] using mass)
  rw [finish,checked,budget,ite_eq_left len]
  exact ⟨len, card, nonempty, parity, near, cell, closest⟩

variable {Θ : Type} (env : PMF Θ) (moves : Θ → List (Vec n))
    (order : Fin n ≃ Fin (15*d) ⊕ Fin m) (sampler : Θ → Front.Sampler d m n B)

def build (k a w R : ℕ) :=
  env.bind fun θ => (Poisson.uniform (Front.Bits (Front.totalBits d m n k w B R))).map
    fun bits => finish A t q δ d a (moves θ) (Front.matrixRoots order k a w R (sampler θ) bits)

theorem build_length {ys : List (Vec n)}
    (h : ys ∈ (build A t q δ env moves order sampler k a w R).support) :
    ys.length ≤ budget a d := by
  obtain ⟨θ, _, h⟩ := (PMF.mem_support_bind_iff ..).mp h
  obtain ⟨bits, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp h
  exact finish_length ..


/-- The same preprocessed history determines the moves and the leaf sampler.
The two failure events may be arbitrarily dependent. -/
theorem build_failure (hA : LinearIndependent ℚ A.col) (hq : 0 < q) (hδ : 0 ≤ δ)
    (tol : (Real.pi / Real.log 2) * (δ:ℝ) ≤ d*(q:ℝ))
    (reps : 32*(min n (a+18*d)+u) ≤ R)
    (hk : 3 ≤ k) (hw : (2*(k+1)+1)*(k+1)+4 ≤ w) (hd : 8*(k+1+1) ≤ d)
    (width : Grid.Admissible (groupOf A) d (Real.sqrt (q:ℝ)))
    (mass : ratio (groupOf A) (origin t) (Real.sqrt (q:ℝ)) ≤ (2:ℝ)^a)
    (bad : Set Θ)
    (prec : ∀ θ ∈ env.support, θ ∉ bad →
      Front.Precise (Front.layout hA order) (Front.coordinates hA) (Front.target t)
        (sampler θ) width.1 k w) :
    eventProb (build A t q δ env moves order sampler k a w R) {ys | Good A t δ d a ys}ᶜ ≤
      eventProb env bad + eventProb (env.map moves) {xs | NetDepth.Covered A d q xs}ᶜ +
        Real.exp (-(u:ℝ)) := by
  let miss := moves ⁻¹' {xs | NetDepth.Covered A d q xs}ᶜ
  rw [eventProb_map]
  unfold build
  refine (charge_bad env _ (bad ∪ miss) _ (Real.exp_pos _).le ?_).trans
    (add_le_add_left (eventProb_union_le env bad miss) _)
  intro θ hθ good
  have h₁ : θ ∉ bad := fun e => good (Or.inl e)
  have covered : NetDepth.Covered A d q (moves θ) := by
    by_contra h
    exact good (Or.inr h)
  rw [eventProb_compl,eventProb_map]
  have hit := Front.matrix_call hA order (sampler θ) hq hδ tol reps hk hw hd width mass
    (prec θ hθ h₁)
  apply sub_le_comm.mp
  refine hit.trans (eventProb_mono _ ?_)
  intro bits hbits
  exact finish_good A t q δ hA hq hδ tol width mass covered hbits.2.1 hbits.2.2

theorem build_from_svp {S : FasterSVP.RAM.Program} {ρ : ℝ} (hS : Spec.ExactSVP S ρ)
    (hA : LinearIndependent ℚ A.col) (hq : 0 < q) (hδ : 0 ≤ δ)
    (tol : (Real.pi / Real.log 2) * (δ:ℝ) ≤ d*(q:ℝ))
    (reps : 32*(min n (a+18*d)+u) ≤ R)
    (hk : 3 ≤ k) (hw : (2*(k+1)+1)*(k+1)+4 ≤ w) (hd : 8*(k+1+1) ≤ d)
    (hn : 132*d ≤ n)
    (width : Grid.Admissible (groupOf A) d (Real.sqrt (q:ℝ)))
    (mass : ratio (groupOf A) (origin t) (Real.sqrt (q:ℝ)) ≤ (2:ℝ)^a)
    {r : ℕ} (room : 4*n*Real.sqrt (q:ℝ) ≤ (2:ℝ)^r)
    (law : env.map moves = Moves.sample A hS r d J)
    (bad : Set Θ) (prec : ∀ θ ∈ env.support, θ ∉ bad →
      Front.Precise (Front.layout hA order) (Front.coordinates hA) (Front.target t)
        (sampler θ) width.1 k w) :
    let μ := build A t q δ env moves order sampler k a w R
    (∀ ys ∈ μ.support, ys.length ≤ budget a d) ∧
    1 - (eventProb env bad + 1/(2:ℝ)^(J+2) + Real.exp (-(u:ℝ))) ≤
      eventProb μ {ys | Good A t δ d a ys} := by
  intro μ
  refine ⟨fun _ h => build_length A t q δ env moves order sampler h, ?_⟩
  have h := build_failure A t q δ env moves order sampler hA hq hδ tol reps hk hw hd
    width mass bad prec
  rw [law, eventProb_compl] at h
  have he := Moves.sample_failure A hS hA hq (by omega : 1 ≤ d) hn width.2.2 room J
  unfold μ
  exact sub_le_comm.mp (h.trans (by gcongr))

end CVPRelease.Lists
