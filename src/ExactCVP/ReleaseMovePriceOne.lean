import ExactCVP.ReleaseMovePriceDispatch

/-! # A single uniform budget for a draw followed by a reset -/

namespace CVPRelease.MovePrice

open Spec (Basis cvpBits)
open MatVec (Mat)
open LinftySVP.Algorithm (Program)
open CVP.Parameters (Cost HasRate)

variable {m n h u L P o : ℕ} {B : Basis m n} {M : Mat m n} {e : ℤ}
  {U F : Cost} {ρ : ℝ}

/-- The two relocated prices refer to the adapter and dispatch entry PCs. -/
noncomputable def costBudget (S : Program) (U F : Cost) (pc : ℕ) : Cost := fun n L =>
  initBudget F pc n L + transferBudget F (pc+355) 19 n L +
    dispatchBudget S U (bankBits F) F (pc+355) n L

theorem costBudget_rate (hu : HasRate U ρ) (hf : HasRate F 0) (S : Program) (pc : ℕ) :
    HasRate (costBudget S U F pc) (max 0 ρ) :=
  (((initBudget_rate hf pc).add (transferBudget_rate hf (pc+355) 19)).raise
    (le_max_left ..)).add (dispatchBudget_rate hu (bankBits_rate hf) hf S (pc+355))

theorem Bounds.cost_le (b : Bounds B M e h u L) (hp : P.size ≤ F n L)
    (ho : o.size ≤ F n L) (S : Program) (U : Cost) (pc : ℕ) :
    MoveOne.cost S U B M e P h pc o u ≤ costBudget S U F pc n L :=
  Nat.add_le_add (Nat.add_le_add (b.init_le hp pc) (b.fee_le hp pc))
    (b.serviceCost_le hp ho S U pc)

/-- A common price including the reset at an independently specified PC. -/
noncomputable def budget (S : Program) (U F : Cost) (pc resetPC : ℕ) : Cost := fun n L =>
  costBudget S U F pc n L + resetBudget F resetPC n L

theorem budget_rate (hu : HasRate U ρ) (hf : HasRate F 0) (S : Program) (pc resetPC : ℕ) :
    HasRate (budget S U F pc resetPC) (max 0 ρ) :=
  (costBudget_rate hu hf S pc).add ((resetBudget_rate hf resetPC).raise (le_max_left ..))

theorem Bounds.one_le (b : Bounds B M e h u L) (hp : P.size ≤ F n L) (ho : o.size ≤ F n L)
    (S : Program) (U : Cost) (pc resetPC : ℕ) :
    MoveOne.cost S U B M e P h pc o u + MoveOne.resetCost P h u e B resetPC ≤
      budget S U F pc resetPC n L :=
  Nat.add_le_add (b.cost_le hp ho S U pc) (b.resetCost_le hp resetPC)

/-- The same cost functions work simultaneously for all rational instances,
tapes and addresses. The clock need not price the preprocessing that led to
the tapes. The reset and the number of extra cells separately have rate zero. -/
theorem uniform (hu : HasRate U ρ) (hf : HasRate F 0) (S : Program) (pc resetPC : ℕ) :
    HasRate (budget S U F pc resetPC) (max 0 ρ) ∧
    HasRate (costBudget S U F pc) (max 0 ρ) ∧
    HasRate (resetBudget F resetPC) 0 ∧ HasRate incrementBudget 0 ∧
    ∀ {m n : ℕ} {A : Basis m n} (t : Fin m → ℚ), LinearIndependent ℚ A.col →
      ∀ (x : Greedy.Tapes n) (P o : ℕ),
        let L := (cvpBits A t).length
        let B := (Greedy.replay A x n).basis
        let M := GramRebase.matrix (GramRebase.current A t x n)
        let e : ℤ := Twice.inputDen A t
        let u := Moves.gridExponent B
        let h := Moves.height B u
        P.size ≤ F n L → o.size ≤ F n L →
        MoveOne.cost S U B M e P h pc o u + MoveOne.resetCost P h u e B resetPC ≤
          budget S U F pc resetPC n L ∧
        MoveOne.cost S U B M e P h pc o u ≤ costBudget S U F pc n L ∧
        MoveOne.resetCost P h u e B resetPC ≤ resetBudget F resetPC n L ∧
        MoveOne.increment h B ≤ incrementBudget n L := by
  refine ⟨budget_rate hu hf S pc resetPC, costBudget_rate hu hf S pc,
    resetBudget_rate hf resetPC, incrementBudget_rate, ?_⟩
  intro m n A t full x P o L B M e u h hp ho
  have b := of_replay full t x n
  exact ⟨b.one_le hp ho S U pc resetPC, b.cost_le hp ho S U pc,
    b.resetCost_le hp resetPC, b.increment_le⟩

#print axioms costBudget_rate
#print axioms budget_rate
#print axioms Bounds.cost_le
#print axioms Bounds.one_le
#print axioms uniform

end CVPRelease.MovePrice
