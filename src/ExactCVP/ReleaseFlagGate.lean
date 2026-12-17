import ExactCVP.ReleaseFlagAssembly
import ExactCVP.ReleaseFlagStart

/-!
# Removing the bootstrap obligation from the public machine reduction

A single real image initializes the original fields, both integer views
and the identity matrix before testing the remaining rank. Only the code
for preparing one projection, committing a basis update and the search
continuation remains to be supplied to this linker.
-/
namespace CVPRelease.FlagGate
open LinftySVP.Algorithm (Program)
open CVP.Parameters (Cost Fits HasRate alpha)
open Spec (Basis cvpBits)
open CVPRelease.FlagImage (Budget Kernel Tasks Fragments Sites)
open CVP.Parameters (Schedule)

structure Pieces where
  project : ℕ → Program
  update : ℕ → Program
  search : Schedule → Program → Program → ℕ → Program

def parts (f : Pieces) : Fragments := ⟨FlagStart.code,f.project,f.update,f.search⟩
def link (f : Pieces) : Spec.Builder := FlagImage.link (parts f)

def budget (c : Schedule) (reserve pre post : Cost) : Budget :=
  ⟨fun _ L => FlagStart.fee c L,reserve,pre,post⟩

variable {f : Pieces} {H S Z : Program} {c : Schedule} {m n : ℕ}
    {A : Basis m n} {t : Fin m → ℚ} {reserve pre post : Cost}

theorem guard (f : Pieces) : FlagImage.guardPC (parts f) = 298 := by
  change 261+(FlagStart.code 261).length = _
  rw [FlagStart.code_length]

theorem head (f : Pieces) : FlagImage.headPC (parts f) = 300 := by
  rw [FlagImage.headPC,guard]

theorem call (f : Pieces) :
    FlagImage.batchPC (parts f) = 300+(f.project 300).length := by
  rw [FlagImage.batchPC,head]; rfl

theorem body_length (f : Pieces) (c : Schedule) (S Z : Program) :
    let pc := 300 + (f.project 300).length
    let u := pc+(227+16*S.length)
    let e := u+(f.update u).length+1
    (link f c S Z).length = e + (f.search c S Z e).length + 120 := by
  intro pc u e
  have upd : FlagImage.updatePC (parts f) S = u := by
    rw [FlagImage.updatePC,BatchPick.length,call]
  have endSite : FlagImage.tailPC (parts f) S = e := by
    rw [FlagImage.tailPC,FlagImage.repeatPC,upd]; rfl
  rw [link,FlagImage.length,head,upd,endSite]
  simp only [parts,FlagStart.code_length,e,u,pc]
  omega

theorem boot (full : LinearIndependent ℚ A.col)
    (k : Kernel (parts f) H S c (budget c reserve pre post) A t) :
    Tasks (parts f) H S c (budget c reserve pre post) A t := by
  refine ⟨k,?_⟩
  intro s input site
  obtain ⟨before,initial⟩ := input.array
  obtain ⟨z,ticks,run,pc,live,_,data,short,fee⟩ :=
    FlagStart.placed (H:=H) rfl initial full input.pc input.live input.well site
  exact ⟨z,⟨⟨ticks,short,run⟩,fee,live⟩,pc,data⟩

def Missing (f : Pieces) (c : Schedule) (S Z : Program) (U : Cost) (T : ℕ → ℕ) : Prop :=
  ∃ reserve pre post : Cost, HasRate reserve 0 ∧ HasRate pre 0 ∧ HasRate post 0 ∧
    (∀ m n, ∀ A : Basis m n, ∀ t : Fin m → ℚ, LinearIndependent ℚ A.col →
      Kernel (parts f) (link f c S Z) S c (budget c reserve pre post) A t) ∧
    ∃ work fields, HasRate work (1-alpha c) ∧ HasRate fields 0 ∧
      FlagImage.Search (parts f) c S Z U T (budget c reserve pre post) work fields

theorem assembly {U T} (h : Missing f c S Z U T) : FlagImage.Open (parts f) c S Z U T := by
  obtain ⟨reserve,pre,post,hr,hp,hq,k,work⟩ := h
  exact ⟨budget c reserve pre post,⟨FlagStart.fee_rate c,hr,hp,hq⟩,
    fun m n A t full => boot full (k m n A t full),work⟩

def Pending (f : Pieces) : Prop :=
  ∀ {c : Schedule} {S Z : Program} {ρ δ : ℝ},
    Fits c ρ δ → ∀ hs : Spec.ExactSVP S ρ, Spec.Triangle Z δ →
      ∀ T K, 0 < (K:ℕ) → (∀ P : ℕ, 2 ≤ P → ((T P:ℕ):ℝ) ≤ K * (P:ℝ)^((3:ℝ)-δ)) →
        Signed.Calls Z T → Missing f c S Z (Rect.cost hs) T

theorem quantitative (h : Pending f) : Public.QuantitativeReduction (link f) := by
  apply FlagImage.quantitative
  intro c S Z ρ δ fit hs hz T K positive rate calls
  exact assembly (h fit hs hz T K positive rate calls)

theorem reduction (h : Pending f) : Spec.Reduction (link f) :=
  Public.QuantitativeReduction.reduction (quantitative h)

#print axioms parts
#print axioms link
#print axioms boot
#print axioms body_length
#print axioms quantitative
#print axioms reduction
end CVPRelease.FlagGate
