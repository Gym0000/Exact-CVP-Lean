import ExactCVP.ReleaseHotTrial
import ExactCVP.ReleaseRoundStart

/-! # The complete instruction image, including the two physical trial bodies

This file fixes code and checks the linked offsets. The statement at
the end remains conditional. The open local contracts and their uniform
numerical bounds are displayed separately in `Obligations`.
-/
namespace CVPRelease.ReleaseImage
open LinftySVP.Algorithm (Program State)
open CVP.Parameters (Schedule Cost Fits HasRate alpha)
open Spec (Basis Coeff cvpBits)
open RoundImage (Branches)
open RoundStart (core capacity baseWidth)
open Greedy (replay)

def slots (c : Schedule) (Z : Program) : Branches :=
  ⟨ListInvoke.direct,HotPair.program c Z⟩

def family : RoundStart.Family := fun c _ Z => RoundStack.branches (slots c Z)
def compile : Spec.Builder := RoundStart.compile (RoundStart.body family)

variable {c : Schedule} {S Z : Program} {pc : ℕ}

theorem body_length (c : Schedule) (S Z : Program) (pc : ℕ) :
    (RoundStart.body family c S Z pc).length = 39990+32*Z.length := by
  change (RoundStack.program (slots c Z) pc).length = _
  rw [RoundStack.length,RoundStack.directLength,RoundStack.pairedLength]
  change 579 + (ListInvoke.direct _).length + (HotPair.program c Z _).length = _
  rw [ListInvoke.direct_length,HotPair.length];omega

theorem length (c : Schedule) (S Z : Program) :
    (compile c S Z).length = 44793 + 32*S.length + 32*Z.length := by
  rw [compile,RoundStart.compile_length,RoundStart.finish,body_length,(RoundStart.start_eq S).2]
  omega

theorem placed (c : Schedule) (S Z : Program) :
    let P := compile c S Z
    let D := 4784 + 32*S.length
    let H := 15565 + 32*S.length
    Guest.Placed P (4629+32*S.length) (RoundStack.program (slots c Z) (4629+32*S.length)) ∧
      Guest.Placed P D (ListInvoke.direct D) ∧ Guest.Placed P H (HotPair.program c Z H) := by
  intro P D H
  have entry : Guest.Placed P (RoundStart.start S)
      (RoundStack.program (slots c Z) (RoundStart.start S)) :=
    (RoundStart.placement (RoundStart.body family) c S Z).2.2.2.2.2
  obtain ⟨one,two⟩ := RoundStack.slots entry
  have d : RoundStack.directPC (RoundStart.start S) = D := by
    rw [RoundStack.direct_eq,(RoundStart.start_eq S).2];unfold D;omega
  have h : RoundStack.pairedPC (slots c Z) (RoundStart.start S) = H := by
    rw [RoundStack.paired_eq,RoundStack.directLength]
    change _ + _ + (ListInvoke.direct _).length = H
    rw [ListInvoke.direct_length,(RoundStart.start_eq S).2];unfold H;omega
  rw [d] at one
  rw [h] at two
  rw [(RoundStart.start_eq S).2] at entry
  exact ⟨entry,one,two⟩

def Obligations : Prop :=
  ∀ {c : Schedule} {S Z : Program} {ρ δ : ℝ}, Fits c ρ δ →
    ∀ hs : Spec.ExactSVP S ρ, Spec.Triangle Z δ →
    ∀ T K, 0 < (K:ℕ) → (∀ N : ℕ, 2 ≤ N → ((T N:ℕ):ℝ) ≤ K * (N:ℝ)^((3:ℝ)-δ)) →
    Signed.Calls Z T →
    ∃ hi cap : Cost, HasRate hi (1-alpha c) ∧ HasRate cap 0 ∧
    ∀ m n, Regime.main c n = true → ∀ A : Basis m n, ∀ t : Fin m → ℚ,
      LinearIndependent ℚ A.col →
    ∀ x ∈ (Greedy.history A (Driver.rounds n) S (Rect.cost hs) n).support,
    ∀ us ∈ (ForestInput.moving (replay A x n).basis RecPlan.fair
      (NetCall.service S (Rect.cost hs)) c 4).support,
    ∀ z, RoundStart.Ready c A t x us z → z.pc = RoundStart.start S →
    let L := (cvpBits A t).length
    ∃ w G growth D H,
      let r := core c A t x z Z T w G growth
      baseWidth n L ≤ w ∧ n ≤ growth.fallback ∧ capacity z.mem growth ≤ G ∧ G.size ≤ cap n L ∧
      RoundStack.total r (slots c Z) z.pc D H ≤ hi n L ∧
      RoundStack.Direct (compile c S Z) r ListInvoke.direct (RoundStack.directPC z.pc) D ∧
      RoundStack.Paired (compile c S Z) r (HotPair.program c Z)
        (RoundStack.pairedPC (slots c Z) z.pc) H

theorem quantitative (paid : Obligations) : Public.QuantitativeReduction compile := by
  apply RoundStart.quantitative_calls
  intro c S Z ρ δ fit hs hz T K pos rate calls
  obtain ⟨hi,cap,cost,bits,meter⟩ := paid fit hs hz T K pos rate calls
  refine ⟨hi,cap,cost,bits,?_⟩
  intro m n main A t full x hx us hu z ready loc _ L
  obtain ⟨w,G,growth,D,H,wide,fallback,room,top,time,direct,paired⟩ :=
    meter m n main A t full x hx us hu z ready loc
  let r := core c A t x z Z T w G growth
  exact ⟨w,G,growth,RoundStack.fee r D,RoundStack.fee r H,wide,fallback,room,top,time,
    RoundStack.calls (b:=slots c Z) (ready.base full wide fallback Z T G) direct paired⟩

theorem reduction (paid : Obligations) : Spec.Reduction compile :=
  Public.QuantitativeReduction.reduction (quantitative paid)

#print axioms slots
#print axioms family
#print axioms compile
#print axioms body_length
#print axioms length
#print axioms placed
#print axioms quantitative
#print axioms reduction
end CVPRelease.ReleaseImage
