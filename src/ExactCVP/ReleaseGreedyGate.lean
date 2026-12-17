import ExactCVP.ReleaseUpdate
import ExactCVP.ReleaseReturnGate

/-!
# Reduction to the two search arms after completely implemented preprocessing

All input handling, the adaptive flag calculation, basis transport and
public output are in this code constructor. Only the two searches remain
as code parameters. Their obligations concern the reduced-coordinate law
and a physical vector at the correct PC.
-/
namespace CVPRelease.GreedyGate
open LinftySVP.Algorithm (Program)
open CVP.Parameters (Schedule HasRate Fits alpha)
open Spec (Basis)
open SearchFork (Arms)

def make (r : Arms) : ReturnGate.Parts := ⟨Update.program,r⟩
def pieces (r : Arms) := ReturnGate.build (make r)
def parts (r : Arms) := ProjectBatch.pieces (pieces r)
def link (r : Arms) := ReturnGate.link (make r)

def next (S : Program) := 1603+16*S.length

theorem exit (r : Arms) (S : Program) : FlagImage.tailPC (parts r) S = next S := by
  unfold FlagImage.tailPC FlagImage.repeatPC
  rw [parts,ProjectBatch.update_entry]
  change 842 + 16*S.length + (Update.program _).length + 1 = _
  rw [Update.length,next]; omega

theorem length (r : Arms) (c : Schedule) (S Z : Program) :
    (link r c S Z).length = next S + (SearchFork.code r c S Z (next S)).length + 54 + 120 := by
  rw [link,ReturnGate.room,SearchFork.code_end]
  change SearchFork.finish r c S Z (FlagImage.tailPC (parts r) S)+54+120 = _
  rw [exit]

variable {m n : ℕ} {c : Schedule} {S Z H : Program} {ρ δ : ℝ} {r : Arms}

theorem tasks (A : Basis m n) (t : Fin m → ℚ) (full : LinearIndependent ℚ A.col) :
    FlagImage.Tasks (parts r) H S c (Update.plan c S) A t :=
  FlagGate.boot full (ProjectBatch.kernel full (Update.update rfl full))

/-- A remaining search task never asks how to obtain a reduced basis.
The main arm still has to generate both lists, perform the charged
search and account for failures and the actual truncation decisions. -/
def Pending (r : Arms) : Prop :=
  ∀ {c : Schedule} {S Z : Program} {ρ δ : ℝ},
    Fits c ρ δ → ∀ hs : Spec.ExactSVP S ρ, Spec.Triangle Z δ →
    ∀ T K, 0 < (K:ℕ) → (∀ P : ℕ, 2 ≤ P → ((T P:ℕ):ℝ) ≤ K * (P:ℝ)^((3:ℝ)-δ)) →
    Signed.Calls Z T →
    ∃ lo hi F, HasRate lo 0 ∧ HasRate hi (1-alpha c) ∧ HasRate F 0 ∧
      SearchFork.Build (pieces r).fork c S Z (Rect.cost hs) T (Update.plan c S) lo hi F

theorem quantitative (h : Pending r) : Public.QuantitativeReduction (link r) := by
  apply ReturnGate.quantitative
  intro c S Z ρ δ fit hs hz T K pos rateZ calls
  exact ⟨Update.space,Update.price S,Update.space_rate,Update.price_rate S,
    fun _ _ _ _ full => Update.update rfl full,h fit hs hz T K pos rateZ calls⟩

theorem reduction (h : Pending r) : Spec.Reduction (link r) :=
  Public.QuantitativeReduction.reduction (quantitative h)

#print axioms link
#print axioms exit
#print axioms length
#print axioms tasks
#print axioms quantitative
#print axioms reduction
end CVPRelease.GreedyGate
