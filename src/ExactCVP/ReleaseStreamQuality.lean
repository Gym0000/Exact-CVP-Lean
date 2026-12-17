import ExactCVP.ReleaseStreamObserve

/-! # One useful movement prefix simultaneously for all admissible continuations -/
noncomputable section
namespace CVPRelease.StreamPrefix
open LinftySVP.Algorithm (Program)
open CVP CVP.Parameters CVP.ParityMass CVP.FixedMoves CVP.ListCard CVP.IntegerAveraging ActualTags
open Spec (Basis Coeff)
open GridSolve (walk search cold_hit hot_hit present solves)
open GDD.Prob (eventProb eventProb_map eventProb_mono)
open CVPBase (LLLState)
open Greedy (replay)

abbrev Record (m n : ℕ) := LLLState m n × List ℚ × List (Coeff n)

variable {m n : ℕ} {S : Program} {ρ δ : ℝ} {c : CVP.Parameters.Schedule}

/-- Conditional quality belongs to the finite remaining walk. Every
conforming triangle interpreter is quantified inside this event. -/
def Useful (A : Basis m n) (t : Fin m → ℚ) (c : CVP.Parameters.Schedule) : Set (Record m n) :=
  {y | y.1 ∈ Driver.Good A ∧ y.2.1 = GridSolve.widths y.1.basis ∧
    ∀ Z T, Signed.Calls Z T → 15/16 ≤
      Compete.quality y.1.basis t (StreamGate.walk y.1.basis t c Z T y.2.2)}

theorem uniform (B : Basis m n) (t : Fin m → ℚ)
    (hs : Spec.ExactSVP S ρ) (fit : Fits c ρ δ) (ok : Regime.Valid c n)
    (ready : Projector.Ready B n) :
    ∃ D : Set (List (Coeff n)), 63/64 ≤ eventProb
      (ForestInput.moving B RecPlan.fair (NetCall.service S (Rect.cost hs)) c 4) D ∧
      ∀ us ∈ D, ∀ Z T, Signed.Calls Z T →
        15/16 ≤ Compete.quality B t (StreamGate.walk B t c Z T us) := by
  obtain ⟨p,hp⟩ := Discrete.attained (groupOf B) (origin t)
  obtain ⟨i,j,u,v,_,eu,ev,hu,uv,lo,hi,_,_,alt⟩ :=
    grid_transition B t p ready.independent (ok.large fit) hp
  have gu := present B (List.getElem_mem i.isLt) eu
  have gv := present B (List.getElem_mem j.isLt) ev
  rcases alt with coldCase | hotCase
  · refine ⟨_,Prepared.covered B hs fit ok ready hu gu (.inr rfl) lo,?_⟩
    intro us net Z T _
    rw [StreamGate.walk,← GridOrder.order]
    exact cold_hit B t fit ok ready hu gu lo coldCase net _
  · refine ⟨_,Prepared.covered B hs fit ok ready (hu.trans_le uv) gv (.inl rfl) hi,?_⟩
    intro us net Z T calls
    rw [StreamGate.walk,← GridOrder.order]
    exact hot_hit B t fit ok ready hu uv gu gv lo hi net (solves B t fit ok ready calls hu lo hp) hotCase

theorem joint (A : Basis m n) (t : Fin m → ℚ)
    (hs : Spec.ExactSVP S ρ) (fit : Fits c ρ δ) (ok : Regime.Valid c n)
    (full : LinearIndependent ℚ A.col) :
    91/96 ≤ eventProb ((law c S (Rect.cost hs) A).map (observe A)) (Useful A t c) := by
  let M := Greedy.history A (Driver.rounds n) S (Rect.cost hs) n
  have good : 26/27 ≤ eventProb M {x | replay A x n ∈ Driver.Good A} := by
    have p := Driver.prepared A hs full
    rw [Greedy.law_eq_map,eventProb_map] at p
    exact p
  rw [eventProb_map,law]
  refine le_trans (by norm_num : (91:ℝ)/96 ≤ (26/27)*(63/64)) ?_
  refine Given.bind_lower _ _ _ _ good (by norm_num) ?_
  intro x _ hx
  obtain ⟨D,high,every⟩ := uniform (replay A x n).basis t hs fit ok hx.2.2
  rw [draw,eventProb_map]
  exact high.trans (eventProb_mono _ (fun us hu => ⟨hx,rfl,every us hu⟩))

#print axioms uniform
#print axioms joint
end CVPRelease.StreamPrefix
