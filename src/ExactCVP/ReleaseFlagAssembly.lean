import ExactCVP.ReleaseFlagIteration

/-!
# Public quantitative theorem with the greedy caller in the code image

The bootstrap, projection and basis update have deterministic interfaces
at their exact PCs. The batch, guards, zero-rank path, and conditional
joint law are proved inside this assembly. The search continuation starts
after the last back edge, on actual integer inputs and no success event.
-/
noncomputable section
namespace CVPRelease.FlagImage
open LinftySVP.Algorithm (Program State)
open CVP.Parameters
open Spec (Basis Coeff cvpBits)
open CVPRelease.Flow
open Greedy (Tapes history replay)
open Services (after oneSVP oneZWT)

variable {p : Fragments} {S Z : Program} {c : CVP.Parameters.Schedule} {U : Cost}
    {T : ℕ → ℕ} {ρ δ : ℝ} {b : Budget} {m n : ℕ} {A : Basis m n} {t : Fin m → ℚ}

/-- One contiguous CPU interval still to implement, from the prepared
state to the caller of the real public output writer. -/
def Search (p : Fragments) (c : CVP.Parameters.Schedule) (S Z : Program)
    (U : Cost) (T : ℕ → ℕ) (b : Budget) (work fields : Cost) : Prop :=
  ∀ m n, ∀ A : Basis m n, ∀ t : Fin m → ℚ, LinearIndependent ℚ A.col →
  ∀ x ∈ (Greedy.history A (Driver.rounds n) S U n).support, ∀ s,
    Cursor p S c b A t x n s → s.pc = tailPC p S →
    Guest.Placed (link p c S Z) s.pc (p.tail c S Z s.pc) →
    let L := (cvpBits A t).length
    ∃ μ, ExitFields.BodyRun c (ColumnGate.prepend (body p) c S Z) s L (work n L) (fields n L)
      (after RecPlan.fair (oneSVP S U) (oneZWT Z T) c t (replay A x n)) μ

/-- The internal obligations deliberately do not assume a probability
of a good basis, a correct selection, or a bound on the solver's clocks. -/
def Open (p : Fragments) (c : CVP.Parameters.Schedule) (S Z : Program)
    (U : Cost) (T : ℕ → ℕ) : Prop :=
  ∃ b : Budget, b.Small ∧
    (∀ m n, ∀ A : Basis m n, ∀ t : Fin m → ℚ, LinearIndependent ℚ A.col →
      Tasks p (link p c S Z) S c b A t) ∧
    ∃ work fields, HasRate work (1-alpha c) ∧ HasRate fields 0 ∧
      Search p c S Z U T b work fields

theorem transition :
    Driver.law c S Z U T A t =
      (Greedy.history A (Driver.rounds n) S U n).bind (fun x =>
        after RecPlan.fair (oneSVP S U) (oneZWT Z T) c t (replay A x n)) := by
  rw [Driver.law_bind,Greedy.law_eq_map,PMF.bind_map]
  rfl

theorem suffix {work fields : Cost} {s : State}
    (front : Sites p (link p c S Z) S)
    (tasks : Tasks p (link p c S Z) S c b A t)
    (hs : Spec.ExactSVP S ρ) (full : LinearIndependent ℚ A.col)
    (ready : ColumnGate.Ready c A t s)
    (search : Search p c S Z (Rect.cost hs) T b work fields)
    (pl : Guest.Placed (link p c S Z) (tailPC p S) (p.tail c S Z (tailPC p S))) :
    let L := (cvpBits A t).length
    let spent := total p S (Rect.cost hs) b.grow b.boot b.pre b.post n L
    ∃ μ, ExitFields.BodyRun c (ColumnGate.prepend (body p) c S Z) s L (spent+work n L)
      (fields n L) (Driver.law c S Z (Rect.cost hs) T A t) μ := by
  intro L spent
  obtain ⟨μ,steps⟩ := FlagImage.history front tasks hs full ready n le_rfl
  let bodyText := ColumnGate.prepend (body p) c S Z
  let endAt (v : Coeff n) (z : State) := ExitFields.Row L (fields n L) ⟨v,z,0⟩ ∧
    z.pc = 192 + bodyText.length
  let q := fun x : Tapes n =>
    after RecPlan.fair (oneSVP S (Rect.cost hs)) (oneZWT Z T) c t (replay A x n)
  have cont (z) (hz : z ∈ μ.support) (h : Cursor p S c b A t z.value n z.state) :
      ∃ ν, Stage (link p c S Z) z.state (work n L) (q z.value) endAt ν := by
    have pc : z.state.pc = tailPC p S := h.pc.trans (ite_eq_right (Nat.lt_irrefl _))
    have visible : z.value ∈ (Greedy.history A (Driver.rounds n) S (Rect.cost hs) n).support := by
      rw [← steps.law]
      exact (PMF.mem_support_map_iff ..).mpr ⟨_,hz,rfl⟩
    obtain ⟨ν,run⟩ := search m n A t full z.value visible z.state h pc (by rw [pc]; exact pl)
    refine ⟨ν,run.run,run.marginal,?_⟩
    intro y hy
    obtain ⟨data,atPC,clock⟩ := run.returns y hy
    exact ⟨⟨⟨data.live,data.buffer⟩,atPC⟩,clock⟩
  obtain ⟨ν,done⟩ := steps.follow q cont
  refine ⟨ν,done.segment,done.law.trans transition.symm,?_⟩
  intro y hy
  obtain ⟨⟨data,atPC⟩,clock⟩ := done.post y hy
  exact ⟨⟨data.live,data.buffer⟩,atPC,clock⟩

theorem assembly (fit : Fits c ρ δ) (hs : Spec.ExactSVP S ρ)
    (tasks : Open p c S Z (Rect.cost hs) T) :
    ColumnGate.Remainder (body p) c S Z hs T := by
  obtain ⟨b,bounds,first,work,fields,hw,hf,tail⟩ := tasks
  have rate := total_rate fit (Rect.cost_rate hs) bounds.grow bounds.boot bounds.pre bounds.post p S
  refine ⟨_,fields,rate.add hw,hf,?_⟩
  intro m n A t full s ready pl
  rw [ready.pc] at pl
  obtain ⟨loc,finish⟩ := FlagImage.split
    (show Guest.Placed (link p c S Z) 261 (body p c S Z) from pl)
  exact suffix loc (first m n A t full) hs full ready tail finish

/-- Only the remaining local implementation tasks are quantified here.
A final closed compiler must instantiate every fragment with actual code. -/
def Pending (p : Fragments) : Prop :=
  ∀ {c : CVP.Parameters.Schedule} {S Z : Program} {ρ δ : ℝ},
    Fits c ρ δ → ∀ hs : Spec.ExactSVP S ρ, Spec.Triangle Z δ →
      ∀ T K, 0 < (K:ℕ) → (∀ P : ℕ, 2 ≤ P → ((T P:ℕ):ℝ) ≤ K * (P:ℝ)^((3:ℝ)-δ)) →
        Signed.Calls Z T → Open p c S Z (Rect.cost hs) T

theorem quantitative (h : Pending p) : Public.QuantitativeReduction (link p) := by
  apply ColumnGate.quantitative
  intro c S Z ρ δ fit hs hz T K pos rate calls
  exact assembly fit hs (h fit hs hz T K pos rate calls)

theorem reduction (h : Pending p) : Spec.Reduction (link p) :=
  Public.QuantitativeReduction.reduction (quantitative h)

#print axioms transition
#print axioms assembly
#print axioms quantitative
#print axioms reduction
end CVPRelease.FlagImage
