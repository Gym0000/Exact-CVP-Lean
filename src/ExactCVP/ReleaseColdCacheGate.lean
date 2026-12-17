import ExactCVP.ReleaseColdCacheTrials

/-!
# Inserting the rebuild between the filters and the outer trials

Only the continuation is supplied by the caller. Its law is read from
the post-cache state, with the same greedy history and movement samples.
The time of the rebuild is added once, outside all repetitions.
-/
namespace CVPRelease.ColdCache

open LinftySVP.Algorithm (Program)
open CVP.Parameters (Schedule Cost Fits HasRate alpha)
open Spec (Basis cvpBits)
open Greedy (replay)
open FlagImage (Stage)
open LargeGate (Main)

def route (body : Main) : Main :=
  fun c S Z pc => program pc ++ body c S Z (pc+239)

def compile (body : Main) := TrialGate.compile (route body)
def entryPC (S : Program) := TrialGate.start S + 239
def finishPC (body : Main) (c : Schedule) (S Z : Program) :=
  entryPC S + (body c S Z (entryPC S)).length

theorem entryPC_eq (S : Program) : entryPC S = 4564 + 32*S.length := by
  rw [entryPC, TrialGate.start]; omega

theorem finishPC_eq (body : Main) (c : Schedule) (S Z : Program) :
    TrialGate.finish (route body) c S Z = finishPC body c S Z := by
  rw [TrialGate.finish, route, List.length_append, length, size_eq, ← Nat.add_assoc]
  rfl

theorem compile_length (body : Main) (c : Schedule) (S Z : Program) :
    (compile body c S Z).length = finishPC body c S Z + 174 := by
  rw [compile, TrialGate.length, finishPC_eq]

theorem installed (body : Main) (c : Schedule) (S Z : Program) :
    Guest.Placed (compile body c S Z) (TrialGate.start S) (program (TrialGate.start S)) ∧
    Guest.Placed (compile body c S Z) (TrialGate.start S + 64)
      (CacheRAM.fullProgram (TrialGate.start S + 64)) ∧
    Guest.Placed (compile body c S Z) (entryPC S) (body c S Z (entryPC S)) := by
  have site := TrialGate.site (route body) c S Z
  unfold route at site
  have left := Compile.placed_left site
  have right := Compile.placed_right site
  rw [length, size_eq] at right
  exact ⟨left, (placement left).2.1, right⟩

/-- This is the residual obligation for an implementation of the outer
trials. It starts with a ready canonical cache, including on histories
where preprocessing failed to find the preferred basis. -/
def Pending (body : Main) : Prop :=
  ∀ {c : Schedule} {S Z : Program} {ρ δ : ℝ},
    Fits c ρ δ → ∀ hs : Spec.ExactSVP S ρ, Spec.Triangle Z δ →
    ∀ T K, 0 < (K:ℕ) → (∀ P : ℕ, 2 ≤ P → ((T P:ℕ):ℝ) ≤ K * (P:ℝ)^((3:ℝ)-δ)) →
    Signed.Calls Z T →
    ∃ hi F : Cost, HasRate hi (1-alpha c) ∧ HasRate F 0 ∧
    ∀ m n, Regime.main c n = true → ∀ A : Basis m n, ∀ t : Fin m → ℚ,
      LinearIndependent ℚ A.col →
    ∀ x ∈ (Greedy.history A (Driver.rounds n) S (Rect.cost hs) n).support,
    ∀ us ∈ (ForestInput.moving (replay A x n).basis RecPlan.fair
      (NetCall.service S (Rect.cost hs)) c 4).support,
    ∀ y, Ready c A t x us y → y.pc = entryPC S →
      Guest.Placed (compile body c S Z) y.pc (body c S Z y.pc) →
    let L := (cvpBits A t).length
    ∃ ν, Stage (compile body c S Z) y (hi n L)
      (Positions.walk (replay A x n).basis t y.mem c Z T)
      (SearchFork.reached (finishPC body c S Z) L (F n L) (replay A x n).change) ν

variable {body : Main}

theorem needed (h : Pending body) : TrialGate.Pending (route body) := by
  intro c S Z ρ δ fit hs hz T K pos rateZ calls
  obtain ⟨hi, F, time, space, run⟩ := h fit hs hz T K pos rateZ calls
  have pre := (rate fit (TrialGate.start S)).raise (sub_nonneg.mpr fit.alpha_lt_one.le)
  refine ⟨_, F, pre.add time, space, ?_⟩
  intro m n main A t full x history us moves z input pc here L
  unfold route at here
  obtain ⟨y, step⟩ := from_positions full input (Compile.placed_left here)
  have loc : y.pc = entryPC S := by rw [step.pc, pc, entryPC]
  obtain ⟨ν, turns⟩ := run m n main A t full x history us moves y step.post loc
    (by rw [loc]; exact (installed body c S Z).2.2)
  have path := step.path
  rw [pc] at path
  rw [finishPC_eq, ← step.law Z T]
  exact turns.before path

theorem quantitative (h : Pending body) : Public.QuantitativeReduction (compile body) :=
  TrialGate.quantitative (needed h)

theorem reduction (h : Pending body) : Spec.Reduction (compile body) :=
  Public.QuantitativeReduction.reduction (quantitative h)

#print axioms route
#print axioms compile
#print axioms installed
#print axioms compile_length
#print axioms needed
#print axioms quantitative
#print axioms reduction
end CVPRelease.ColdCache
