import ExactCVP.ReleaseSharedGram

/-! # Remaining finite grid traversal from measured arrays and a live Gram cache -/
namespace CVPRelease.WalkGate
open LinftySVP.Algorithm (Program State)
open CVP.Parameters (Schedule Cost Fits HasRate alpha)
open Spec (Basis cvpBits Coeff)
open Greedy (Tapes replay)
open FlagImage (Stage)
open LargeGate (Main)

def run (body : Main) : Main := fun c S Z pc => AfterStream.program pc ++ body c S Z (pc+199)
def compile (body : Main) := StreamGate.compile (run body)
def first (S : Program) := 3953+32*S.length
def finish (body : Main) (c : Schedule) (S Z : Program) :=
  first S + (body c S Z (first S)).length

theorem next (S : Program) : StreamGate.first S + 199 = first S := by
  rw [first,StreamGate.first];omega

theorem end_eq (body : Main) (c : Schedule) (S Z : Program) :
    StreamGate.finish (run body) c S Z = finish body c S Z := by
  rw [StreamGate.finish,run,List.length_append,AfterStream.length,← Nat.add_assoc,next,finish]

theorem length (body : Main) (c : Schedule) (S Z : Program) :
    (compile body c S Z).length = finish body c S Z + 174 := by
  have h : (compile body c S Z).length = StreamGate.finish (run body) c S Z + 174 :=
    StreamGate.length (run body) c S Z
  rw [h,end_eq]

variable {body : Main} {c : Schedule} {S Z : Program} {m n : ℕ}
    {A : Basis m n} {t : Fin m → ℚ} {x : Tapes n} {us : List (Coeff n)}

def Input (c : Schedule) (A : Basis m n) (t : Fin m → ℚ) (x : Tapes n)
    (us : List (Coeff n)) (z : State) :=
  ∃ f s, AfterStream.Output c A t x us f s z

/-- No favorable indices or quality hypotheses on B or the stored shared
list occur here. The budget and law must apply to all of these histories. -/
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
    ∀ z, Input c A t x us z → z.pc = first S →
      Guest.Placed (compile body c S Z) z.pc (body c S Z z.pc) →
    let L := (cvpBits A t).length
    ∃ ν, Stage (compile body c S Z) z (hi n L) (StreamGate.walk (replay A x n).basis t c Z T us)
      (SearchFork.reached (finish body c S Z) L (F n L) (replay A x n).change) ν

theorem installed (body : Main) (c : Schedule) (S Z : Program) :
    Guest.Placed (compile body c S Z) (first S) (body c S Z (first S)) := by
  have pl := StreamPrefix.placement (run body) Z c S
  unfold run at pl
  have right := Compile.placed_right pl
  rw [AfterStream.length,next] at right
  exact right

theorem needed (h : Pending body) : StreamGate.Pending (run body) := by
  intro c S Z ρ δ fit hs hz T K pos zrate calls
  obtain ⟨hi,F,time,space,go⟩ := h fit hs hz T K pos zrate calls
  have added := (AfterStream.price_rate fit (StreamGate.first S)).raise
    (sub_nonneg.mpr fit.alpha_lt_one.le)
  refine ⟨_,F,added.add time,space,?_⟩
  intro m n main A t full x history us moves s input pc site L
  unfold run at site
  have hn := (by decide : 0 < 4).trans_le (Regime.runs_iff.mp main).rank
  obtain ⟨z,f,prep,loc,data⟩ := AfterStream.execute full hn input (Compile.placed_left site)
  rw [pc] at prep loc
  rw [next] at loc
  obtain ⟨ν,walk⟩ := go m n main A t full x history us moves z ⟨f,s,data⟩ loc
    (by rw [loc];exact installed body c S Z)
  rw [end_eq]
  exact walk.before prep

theorem quantitative (h : Pending body) : Public.QuantitativeReduction (compile body) :=
  StreamGate.quantitative (needed h)

theorem reduction (h : Pending body) : Spec.Reduction (compile body) :=
  Public.QuantitativeReduction.reduction (quantitative h)

#print axioms compile
#print axioms length
#print axioms installed
#print axioms needed
#print axioms quantitative
#print axioms reduction
end CVPRelease.WalkGate
