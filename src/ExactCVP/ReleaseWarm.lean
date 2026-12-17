import ExactCVP.ReleaseGiven

/-!
# One hot trial on the actual input digit tape

Condition on the preprocessed movement list once. A fresh tag determines
both rational targets, then each forest draws its own table and routing bits.
The search guarantee is only needed on the two good returned lists.
-/
namespace CVPRelease.Warm
open CVP CVP.ListCard CVP.FixedMoves CVP.Parameters CVP.IntegerAveraging
open GDD.Prob ActualTags

abbrev Search (n : ℕ) (M : Type → Type) :=
  (Fin n → Bool) → List (Vec n) → List (Vec n) → M (Vec n)

variable {p n : ℕ} {ρ δ : ℝ} {c : CVP.Parameters.Schedule}
    (A : Spec.Basis p n) (t : Fin p → ℚ) (u v : ℚ) (us : List (Vec n))

def make {M : Type → Type} [Monad M] (bits : RecPlan.SupplyBits M)
    (c : CVP.Parameters.Schedule) (x : Fin p → ℚ) :=
  ListProgram.given A x v (tolerance c n u) bits (hot c n) (table n) 4 us

def atTag {M : Type → Type} [Monad M] (bits : RecPlan.SupplyBits M)
    (c : CVP.Parameters.Schedule) (search : Search n M) (w : Fin n → Bool) :=
  let Y := queries A t w
  make A u v us bits c Y.1 >>= fun xs =>
  make A u v us bits c Y.2 >>= fun ys => search w xs ys

def trial {M : Type → Type} [Monad M] (bits : RecPlan.SupplyBits M)
    (c : CVP.Parameters.Schedule) (search : Search n M) :=
  bits n >>= atTag A t u v us bits c search

noncomputable section
open CVP.ParityMass

def Rows (A : Spec.Basis p n) (x : Fin p → ℚ) (u : ℚ) (c : CVP.Parameters.Schedule) :
    Set (List (Vec n)) :=
  {ys | Lists.Good A x (tolerance c n u) (hot c n) (table n) ys ∧ ys.Nodup}

variable (m : groupOf A) (search : Search n PMF)

def Solves (A : Spec.Basis p n) (t : Fin p → ℚ) (u v : ℚ) (m : groupOf A)
    (c : CVP.Parameters.Schedule) (search : Search n PMF) : Prop :=
  ∀ w, Usable A t m (tolerance c n u) (Real.sqrt (v:ℝ)) w →
    ∀ xs ∈ Rows A (queries A t w).1 u c, ∀ ys ∈ Rows A (queries A t w).2 u c,
      1/4 ≤ eventProb (search w xs ys) {z | Spec.Nearest A t z}

theorem list (fit : Fits c ρ δ) (ok : Regime.Valid c n) (ready : Projector.Ready A n)
    (hu : 0 < u) (le : u ≤ v)
    (width : Grid.Admissible (groupOf A) (hot c n) (Real.sqrt (v:ℝ)))
    (net : Given.net A v us (hot c n) 4)
    (mass : ratio (groupOf A) (origin t) (Real.sqrt (v:ℝ)) ≤ threshold n) :
    31/32 ≤ eventProb (make A u v us RecPlan.fair c t) (Rows A t u c) := by
  obtain ⟨nonneg,tol⟩ := tolerance_bound (ok.large fit) hu.le le
  have h := Given.correct A t v _ us fit ok ready (Or.inl rfl) (hu.trans_le le)
    nonneg tol width (mass.trans (Given.ratio_le n)) net
  exact le_trans (by norm_num) h

theorem usable (fit : Fits c ρ δ) (ok : Regime.Valid c n) (ready : Projector.Ready A n)
    (hu : 0 < u) (le : u ≤ v)
    (width : Grid.Admissible (groupOf A) (hot c n) (Real.sqrt (v:ℝ)))
    (net : Given.net A v us (hot c n) 4) (solve : Solves A t u v m c search)
    (w : Fin n → Bool) (good : Usable A t m (tolerance c n u) (Real.sqrt (v:ℝ)) w) :
    1/8 ≤ eventProb (atTag A t u v us RecPlan.fair c search w) {z | Spec.Nearest A t z} := by
  have l := list A _ u v us fit ok ready hu le width net good.first
  have r := list A _ u v us fit ok ready hu le width net good.second
  refine le_trans (by norm_num : (1:ℝ)/8 ≤ 31/32*(31/32*(1/4))) ?_
  refine Given.bind_lower _ (fun xs => (make A u v us RecPlan.fair c (queries A t w).2).bind
    (search w xs)) _ _ l (by norm_num) ?_
  intro xs _ hx
  exact Given.bind_lower _ (search w xs) _ _ r (by norm_num) (fun ys _ => solve w good xs hx ys)

theorem hit (fit : Fits c ρ δ) (ok : Regime.Valid c n) (ready : Projector.Ready A n)
    (hu : 0 < u) (le : u ≤ v)
    (width : Grid.Admissible (groupOf A) (hot c n) (Real.sqrt (v:ℝ)))
    (net : Given.net A v us (hot c n) 4) (solve : Solves A t u v m c search)
    (freq : 1/(4*(2:ℝ)^labels c n) ≤ eventProb (Draw.fairBits n)
      {w | Usable A t m (tolerance c n u) (Real.sqrt (v:ℝ)) w}) :
    1 ≤ ((32 * 2^labels c n : ℕ):ℝ) *
      eventProb (trial A t u v us RecPlan.fair c search) {z | Spec.Nearest A t z} := by
  have law : Draw.fairBits n = RecPlan.fair n := by rw [Draw.fairBits_uniform]; rfl
  rw [law] at freq
  have lower := Given.bind_lower _ (atTag A t u v us RecPlan.fair c search) _
    {z | Spec.Nearest A t z} freq (by norm_num : (0:ℝ) ≤ 1/8)
    (fun w _ => usable A t u v us m search fit ok ready hu le width net solve w)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left lower (by positivity : (0:ℝ) ≤
    ((32 * 2^labels c n : ℕ):ℝ)))
  push_cast
  have hp : 0 < (2:ℝ)^labels c n := by positivity
  field_simp
  norm_num

end
end CVPRelease.Warm
