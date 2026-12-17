import ExactCVP.ReleaseResidentTurns

/-! # The final action sequence is read from the two actual filtered arrays -/
namespace CVPRelease.TrialGate
open LinftySVP.Algorithm (Program State)
open CVP.Parameters (Schedule Cost Fits HasRate alpha)
open Spec (Basis cvpBits)
open Greedy (replay)
open FlagImage (Stage)
open LargeGate (Main)

def route (body : Main) : Main :=
  fun c S Z pc => Positions.program pc ++ body c S Z (pc+372)
def compile (body : Main) := WalkGate.compile (route body)
def start (S : Program) := 4325 + 32*S.length
def finish (body : Main) (c : Schedule) (S Z : Program) :=
  start S + (body c S Z (start S)).length

theorem skip (S : Program) : WalkGate.first S + 372 = start S := by
  rw [WalkGate.first,start];omega

theorem end_eq (body : Main) (c : Schedule) (S Z : Program) :
    WalkGate.finish (route body) c S Z = finish body c S Z := by
  rw [WalkGate.finish,route,List.length_append,Positions.length,← Nat.add_assoc,skip,finish]

theorem length (body : Main) (c : Schedule) (S Z : Program) :
    (compile body c S Z).length = finish body c S Z + 174 := by
  rw [compile,WalkGate.length,end_eq]

theorem site (body : Main) (c : Schedule) (S Z : Program) :
    Guest.Placed (compile body c S Z) (start S) (body c S Z (start S)) := by
  have image := WalkGate.installed (route body) c S Z
  unfold route at image
  have tail := Compile.placed_right image
  rw [Positions.length,skip] at tail
  exact tail

/-- All random, signed and numerical behavior of the remaining trials
must be paid. Their schedule uses only fields resident at the entry PC. -/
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
    ∀ z, Positions.Ready c A t x us z → z.pc = start S →
      Guest.Placed (compile body c S Z) z.pc (body c S Z z.pc) →
    let L := (cvpBits A t).length
    ∃ ν, Stage (compile body c S Z) z (hi n L)
      (Positions.walk (replay A x n).basis t z.mem c Z T)
      (SearchFork.reached (finish body c S Z) L (F n L) (replay A x n).change) ν

variable {body : Main}

theorem needed (h : Pending body) : WalkGate.Pending (route body) := by
  intro c S Z ρ δ fit hs hz T K pos rateZ calls
  obtain ⟨hi,F,time,space,run⟩ := h fit hs hz T K pos rateZ calls
  have pre := (Positions.rate fit (WalkGate.first S)).raise (sub_nonneg.mpr fit.alpha_lt_one.le)
  refine ⟨_,F,pre.add time,space,?_⟩
  intro m n main A t full x history us moves s input pc here L
  unfold route at here
  have hn := (by decide : 0 < 4).trans_le (Regime.runs_iff.mp main).rank
  obtain ⟨z,path,loc,entry⟩ := Positions.execute full hn
    ((by decide : 0 < 100000).trans_le fit.qmin) input moves (Compile.placed_left here)
  rw [pc] at path loc
  rw [skip] at loc
  obtain ⟨ν,turns⟩ := run m n main A t full x history us moves z entry loc
    (by rw [loc]; exact site body c S Z)
  rw [end_eq,← entry.law]
  exact turns.before path

theorem quantitative (h : Pending body) : Public.QuantitativeReduction (compile body) :=
  WalkGate.quantitative (needed h)

theorem reduction (h : Pending body) : Spec.Reduction (compile body) :=
  Public.QuantitativeReduction.reduction (quantitative h)

#print axioms compile
#print axioms site
#print axioms length
#print axioms needed
#print axioms quantitative
#print axioms reduction
end CVPRelease.TrialGate
