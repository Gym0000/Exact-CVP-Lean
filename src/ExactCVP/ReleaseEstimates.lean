import ExactCVP.ReleaseImageBranches

/-! # Quantitative reduction from numerical bounds alone

`Estimates` is the current remaining hypothesis. It bounds the specific
fees of the deployed program, including each emission, full forest,
list-cleaning continuation and physical triangle search. Its clauses
do not supply an implementation, successful state, probability or law.
-/
namespace CVPRelease.ReleaseImage
open LinftySVP.Algorithm (Program State)
open CVP.Parameters (Schedule Cost Fits HasRate alpha)
open Spec (Basis Coeff cvpBits)
open RoundStart (core capacity baseWidth)
open Greedy (Tapes replay)

structure Prices where
  width : Cost
  direct : Cost
  paired : Cost
  directCells : Cost
  pairedCells : Cost
  bill : Cost
  bound : Cost

def Prices.growth (k : Prices) (n L : ℕ) : TrialFold.Fees :=
  ⟨k.directCells n L,k.pairedCells n L,n,0⟩

def OnInput (k : Prices) (c : Schedule) (S Z : Program) (T : ℕ → ℕ) (K : ℕ)
    {m n : ℕ} (A : Basis m n) (t : Fin m → ℚ) (x : Tapes n) (us : List (Coeff n)) (z : State) : Prop :=
  let L := (cvpBits A t).length
  let w := k.width n L
  let growth := k.growth n L
  let G := capacity z.mem growth
  let r := core c A t x z Z T w G growth
  let P := compile c S Z
  baseWidth n L ≤ w ∧ G.size ≤ k.bound n L ∧
    RoundStack.total r (slots c Z) z.pc (k.direct n L) (k.paired n L) ≤ k.bill n L ∧
    Cold P Z T c A t x z w G growth (RoundStack.directPC z.pc) (k.direct n L) ∧
    Paired P Z T K c A t x us z w G growth (RoundStack.pairedPC (slots c Z) z.pc) (k.paired n L)

def Estimates : Prop :=
  ∀ {c : Schedule} {S Z : Program} {ρ δ : ℝ}, Fits c ρ δ →
    ∀ hs : Spec.ExactSVP S ρ, Spec.Triangle Z δ →
    ∀ T K, 0 < (K:ℕ) → (∀ N : ℕ, 2 ≤ N → ((T N:ℕ):ℝ) ≤ K * (N:ℝ)^((3:ℝ)-δ)) →
    Signed.Calls Z T →
    ∃ k : Prices, HasRate k.bill (1-alpha c) ∧ HasRate k.bound 0 ∧
    ∀ m n, Regime.main c n = true → ∀ A : Basis m n, ∀ t : Fin m → ℚ,
      LinearIndependent ℚ A.col →
    ∀ x ∈ (Greedy.history A (Driver.rounds n) S (Rect.cost hs) n).support,
    ∀ us ∈ (ForestInput.moving (replay A x n).basis RecPlan.fair
      (NetCall.service S (Rect.cost hs)) c 4).support,
    ∀ z, RoundStart.Ready c A t x us z → z.pc = RoundStart.start S →
      OnInput k c S Z T K A t x us z

theorem discharge (fees : Estimates) : Obligations := by
  intro c S Z ρ δ fit hs hz T K pos rate calls
  obtain ⟨k,time,space,all⟩ := fees fit hs hz T K pos rate calls
  refine ⟨k.bill,k.bound,time,space,?_⟩
  intro m n main A t full x hx us hu z ready pc L
  obtain ⟨wide,top,total,d,h⟩ := all m n main A t full x hx us hu z ready pc
  have data := source main full ready
  exact ⟨k.width n L,capacity z.mem (k.growth n L),k.growth n L,k.direct n L,k.paired n L,
    wide,le_rfl,le_rfl,top,total,direct fit data d,paired fit calls rate data h⟩

theorem from_estimates (fees : Estimates) : Public.QuantitativeReduction compile :=
  quantitative (discharge fees)

theorem existence (fees : Estimates) : Spec.Theorem12 :=
  ⟨compile,reduction (discharge fees)⟩

#print axioms compile
#print axioms discharge
#print axioms from_estimates
#print axioms existence
end CVPRelease.ReleaseImage
