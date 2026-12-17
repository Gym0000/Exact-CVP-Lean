import ExactCVP.ReleaseTrialTableRun

/-! # The compiled prefix ending at the first trial consumer instruction -/
namespace CVPRelease.TrialTable
open LinftySVP.Algorithm (Program State)
open CVP.Parameters (Schedule Cost Fits HasRate alpha)
open Spec (Basis Coeff cvpBits)
open Greedy (Tapes replay)
open FlagImage (Stage Local)
open LargeGate (Main)

def route (body : Main) : Main :=
  fun c S Z pc => program pc ++ body c S Z (pc+57)

def compile (body : Main) : Spec.Builder := TrialGate.compile (route body)
def start (S : Program) := 4382 + 32*S.length
def finish (body : Main) (c : Schedule) (S Z : Program) :=
  start S + (body c S Z (start S)).length

theorem skip (S : Program) : TrialGate.start S + 57 = start S := by
  rw [TrialGate.start,start]; omega

theorem end_eq (body : Main) (c : Schedule) (S Z : Program) :
    TrialGate.finish (route body) c S Z = finish body c S Z := by
  rw [TrialGate.finish,route,List.length_append,program_length,← Nat.add_assoc,skip,finish]

theorem length (body : Main) (c : Schedule) (S Z : Program) :
    (compile body c S Z).length = finish body c S Z + 174 := by
  rw [compile,TrialGate.length,end_eq]

theorem table_site (body : Main) (c : Schedule) (S Z : Program) :
    Guest.Placed (compile body c S Z) (TrialGate.start S) (program (TrialGate.start S)) :=
  Compile.placed_left (TrialGate.site (route body) c S Z)

theorem site (body : Main) (c : Schedule) (S Z : Program) :
    Guest.Placed (compile body c S Z) (start S) (body c S Z (start S)) := by
  have image := TrialGate.site (route body) c S Z
  unfold route at image
  have tail := Compile.placed_right image
  rw [program_length,skip] at tail
  exact tail

variable {m n : ℕ} {c : Schedule} {A : Basis m n} {t : Fin m → ℚ} {x : Tapes n}
    {us : List (Coeff n)} {s : State}

/-- The installed table alone needs no service or consumer contract. -/
theorem installed (body : Main) (S Z : Program) (full : LinearIndependent ℚ A.col)
    (entry : Positions.Ready c A t x us s) (pc : s.pc = TrialGate.start S) :
    ∃ z, Local (compile body c S Z) s z (price c (TrialGate.start S) n (cvpBits A t).length) ∧
      z.pc = start S ∧ Ready c A t x us z ∧
      Guest.Placed (compile body c S Z) z.pc (body c S Z z.pc) ∧
      Execution (replay A x n).basis c us (s.mem 131).toNat (compile body c S Z) s z ∧
      ∀ T, walk (replay A x n).basis t z.mem c Z T =
        Positions.walk (replay A x n).basis t s.mem c Z T := by
  have here : Guest.Placed (compile body c S Z) s.pc (program s.pc) := by
    rw [pc]; exact table_site body c S Z
  obtain ⟨z,path,loc,out,act,law⟩ := execute full entry here
  rw [pc] at path loc
  rw [skip] at loc
  exact ⟨z,path,loc,out,by rw [loc]; exact site body c S Z,act,law Z⟩

/-- Only the paid consumer remains. It starts with the descriptors in RAM
and must realize the resulting trial law and the usual change-of-basis exit. -/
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
    ∀ z, Ready c A t x us z → z.pc = start S →
      Guest.Placed (compile body c S Z) z.pc (body c S Z z.pc) →
    let L := (cvpBits A t).length
    ∃ ν, Stage (compile body c S Z) z (hi n L)
      (walk (replay A x n).basis t z.mem c Z T)
      (SearchFork.reached (finish body c S Z) L (F n L) (replay A x n).change) ν

variable {body : Main}

theorem needed (h : Pending body) : TrialGate.Pending (route body) := by
  intro c S Z ρ δ fit hs hz T K pos rateZ calls
  obtain ⟨hi,F,time,space,consumer⟩ := h fit hs hz T K pos rateZ calls
  refine ⟨_,F,(rate fit (TrialGate.start S)).add time,space,?_⟩
  intro m n main A t full x history us moves s input pc _ L
  obtain ⟨z,path,loc,out,here,_,law⟩ := installed body S Z full input pc
  obtain ⟨ν,paid⟩ := consumer m n main A t full x history us moves z out loc here
  rw [end_eq,← law T]
  exact paid.before path

theorem quantitative (h : Pending body) : Public.QuantitativeReduction (compile body) :=
  TrialGate.quantitative (needed h)

theorem reduction (h : Pending body) : Spec.Reduction (compile body) :=
  Public.QuantitativeReduction.reduction (quantitative h)

#print axioms route
#print axioms compile
#print axioms start
#print axioms finish
#print axioms skip
#print axioms length
#print axioms table_site
#print axioms site
#print axioms installed
#print axioms needed
#print axioms quantitative
#print axioms reduction
end CVPRelease.TrialTable
