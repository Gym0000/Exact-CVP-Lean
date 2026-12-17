import ExactCVP.ReleaseListLaw

/-! # Using every scheduled column split on a single input type -/
namespace CVPRelease.GeneralForest
open CVP CVP.IntegerAveraging CVP.Parameters CVP.ListCard CVP.ParityMass GDD.Prob

abbrev Family (M : Type → Type) (p n : ℕ) :=
  Spec.Basis p n → (Fin p → ℚ) → ℚ → ℕ → ℕ → ℕ → M (List (Vec n))

variable {M : Type → Type} [Monad M] {p n d m a u R b : ℕ} {c : Schedule}

/-- The rank-equality test uses the runtime natural numbers. Incorrect
descriptors return the empty list rather than dropping a column. -/
def castCall (bits : RecPlan.SupplyBits M) (p d m n : ℕ) (e : 15*d+m = n) :
    Family M p n :=
  Eq.mp (congrArg (Family M p) e)
    (fun A t q a R b => Forest.program A t q bits (15*d+m) a R b)

def run (bits : RecPlan.SupplyBits M) (d : ℕ) (A : Spec.Basis p n) (t : Fin p → ℚ)
    (q : ℚ) (a R b : ℕ) : M (List (Vec n)) :=
  if e : 15*d+(n-15*d) = n then castCall bits p d (n-15*d) n e A t q a R b
  else pure []

noncomputable section
def Useful (A : Spec.Basis p n) (t : Fin p → ℚ) (q margin : ℚ) (d a : ℕ)
    (xs : List (Vec n)) : Prop :=
  ∀ us, NetDepth.Covered A d q us →
    Lists.Good A t margin d a (Lists.finish A t q margin d a us xs)

def Correct (f : Family PMF p n) (c : Schedule) (d : ℕ) : Prop :=
  ∀ (A : Spec.Basis p n) (t : Fin p → ℚ) (q margin : ℚ) (a u R b : ℕ),
    Regime.Valid c n → Projector.Ready A n →
    (d = hot c n ∨ d = labels c n ∨ d = cold c n) →
    0 < q → 0 ≤ margin → Real.pi / Real.log 2 * (margin:ℝ) ≤ d*(q:ℝ) →
    Grid.Admissible (groupOf A) d (Real.sqrt (q:ℝ)) →
    ratio (groupOf A) (origin t) (Real.sqrt (q:ℝ)) ≤ (2:ℝ)^a →
    32*(min n (a+18*d)+u) ≤ R →
      eventProb (f A t q a R b) {xs | Useful A t q margin d a xs}ᶜ ≤
        1/(2:ℝ)^b + Real.exp (-(u:ℝ))

theorem cast_correct (p : ℕ) (c : Schedule) (e : 15*d+m = n) :
    Correct (castCall RecPlan.fair p d m n e) c d := by
  subst n
  intro A t q margin a u R b ok ready sched hq hδ tol width mass reps
  exact Forest.hit A t q margin ok ready sched hq hδ tol width mass reps b

theorem room (p : Large c n) (sched : d = hot c n ∨ d = labels c n ∨ d = cold c n) :
    15*d+(n-15*d) = n := by
  have := p.width
  obtain ⟨h₁,h₂⟩ := p.nested
  rcases sched with e|e|e <;> omega

theorem hit {ρ δ : ℝ} (fit : Fits c ρ δ) (p n d : ℕ) :
    Correct (p:=p) (n:=n) (run RecPlan.fair d) c d := by
  intro A t q margin a u R b ok ready sched hq hδ tol width mass reps
  have eq := room (ok.large fit) sched
  rw [run,dite_eq_left eq]
  exact cast_correct p c eq A t q margin a u R b ok ready sched hq hδ tol width mass reps

theorem length (A : Spec.Basis p n) (t : Fin p → ℚ) (q : ℚ)
    {xs : List (Vec n)} (h : xs ∈ (run RecPlan.fair d A t q a R b).support) :
    xs.length ≤ R * 2^(a + 19*d + 4*padding n) := by
  have pass {l m : ℕ} (e : 15*d+m = l) (B : Spec.Basis p l) (ys : List (Vec l))
      (hy : ys ∈ (castCall RecPlan.fair p d m l e B t q a R b).support) :
      ys.length ≤ R * 2^(a+19*d+4*padding l) := by
    subst l
    exact Forest.length B t q hy
  unfold run at h
  split at h
  · exact pass _ _ _ h
  · obtain rfl : xs = [] := (PMF.mem_support_pure_iff ..).mp h
    exact Nat.zero_le _

end
end CVPRelease.GeneralForest
