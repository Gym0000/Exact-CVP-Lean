import ExactCVP.ReleaseImageCharge

/-! # It suffices to pay for individual direct and paired requests

Space growth is fixed first. The time bounds for the two trial bodies
may use the resulting binary address bound. The controller, spills and
final output are charged by this theorem.
-/
namespace CVPRelease.ReleaseImage
open LinftySVP.Algorithm (Program State)
open CVP.Parameters (Schedule Cost Fits HasRate alpha gamma)
open Spec (Basis Coeff cvpBits)
open RoundStart (capacity)
open Greedy (Tapes replay)

variable {p : Plan} {c : Schedule} {ρ δ : ℝ} {D H : Cost} {S Z : Program}
  {m n K : ℕ} {A : Basis m n} {t : Fin m → ℚ} {x : Tapes n}
  {us : List (Coeff n)} {z : State} {T : ℕ → ℕ}

def PerTrial (p : Plan) (c : Schedule) (S Z : Program) (T : ℕ → ℕ) (K : ℕ)
    (D H : Cost) (A : Basis m n) (t : Fin m → ℚ) (x : Tapes n) (us : List (Coeff n))
    (z : State) : Prop :=
  let L := (cvpBits A t).length
  let w := p.width n L
  let g := p.growth n L
  let G := capacity z.mem g
  Cold (compile c S Z) Z T c A t x z w G g (RoundStack.directPC z.pc) (D n L) ∧
  Paired (compile c S Z) Z T K c A t x us z w G g (RoundStack.pairedPC (slots c Z) z.pc) (H n L)

theorem aggregate (hp : Valid p) (h : Source c A t x us z) (pc : z.pc = RoundStart.start S)
    (pay : PerTrial p c S Z T K D H A t x us z) :
    OnInput (p.budget c S Z D H) c S Z T K A t x us z :=
  ⟨hp.scorer ..,h.limit p Z T,h.charge p Z T D H pc,pay⟩

def LocalEstimates : Prop :=
  ∀ {c : Schedule} {S Z : Program} {ρ δ : ℝ}, Fits c ρ δ →
    ∀ hs : Spec.ExactSVP S ρ, Spec.Triangle Z δ →
    ∀ T K, 0 < (K:ℕ) → (∀ N : ℕ, 2 ≤ N → ((T N:ℕ):ℝ) ≤ K * (N:ℝ)^((3:ℝ)-δ)) →
    Signed.Calls Z T →
    ∃ (p : Plan) (D H : Cost), Valid p ∧ HasRate D (1-alpha c) ∧ HasRate H (1-gamma c) ∧
    ∀ m n, ∀ A : Basis m n, ∀ t : Fin m → ℚ,
    ∀ x ∈ (Greedy.history A (Driver.rounds n) S (Rect.cost hs) n).support,
    ∀ us ∈ (ForestInput.moving (replay A x n).basis RecPlan.fair
      (NetCall.service S (Rect.cost hs)) c 4).support,
    ∀ z, Source c A t x us z → z.pc = RoundStart.start S →
      PerTrial p c S Z T K D H A t x us z

theorem estimates (pay : LocalEstimates) : Estimates := by
  intro c S Z ρ δ fit hs hz T K pos rate calls
  obtain ⟨p,D,H,valid,cold,hot,localFee⟩ := pay fit hs hz T K pos rate calls
  obtain ⟨time,addr⟩ := valid.budget fit S Z cold hot
  refine ⟨_,time,addr,?_⟩
  intro m n main A t full x hx us hu z ready pc
  have data := source main full ready
  exact aggregate valid data pc (localFee m n A t x hx us hu z data pc)

theorem from_local (pay : LocalEstimates) : Public.QuantitativeReduction compile :=
  from_estimates (estimates pay)

#print axioms compile
#print axioms aggregate
#print axioms estimates
#print axioms from_local
end CVPRelease.ReleaseImage
