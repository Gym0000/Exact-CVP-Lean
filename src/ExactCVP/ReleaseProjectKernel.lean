import ExactCVP.ReleaseProjectBatch
import ExactCVP.ReleaseSearchAssembly

/-!
# The fixed prefix through a complete projected batch in the final caller

The only missing internal interval of a greedy turn is now the deterministic
basis update. The continuation still has to implement both search arms.
-/
namespace CVPRelease.ProjectBatch
open LinftySVP.Algorithm (Program)
open Spec (Basis cvpBits svpBits)
open FlagImage (Budget Kernel Local Picked)
open Greedy (Tapes replay query record)
open CVP.Parameters (Schedule Cost HasRate Fits alpha)

structure Parts where
  update : ℕ → Program
  arms : SearchFork.Arms
  push : ℕ → Program

def Parts.fork (g : Parts) : SearchFork.Pieces := ⟨program,g.update,g.arms,g.push⟩
def pieces (g : Parts) := FlagGate.parts g.fork.toGate
def link (g : Parts) : Spec.Builder := SearchFork.link g.fork

def reserve (growth : Cost) : Cost := fun n L => extra n L + growth n L

def ceiling (growth : Cost) := FlagImage.top (fun n L => reserve growth n L + reserve growth n L)

def budget (c : Schedule) (growth post : Cost) :=
  FlagGate.budget c (reserve growth) (fee (ceiling growth)) post

theorem bounds {growth post : Cost} (c : Schedule) (hg : HasRate growth 0)
    (hp : HasRate post 0) : (budget c growth post).Small := by
  have r := extra_rate.add hg
  exact ⟨FlagStart.fee_rate c,r,fee_rate (FlagImage.top_rate (r.add r)),hp⟩

theorem head (g : Parts) : FlagImage.headPC (pieces g) = 300 := FlagGate.head g.fork.toGate

theorem call (g : Parts) : FlagImage.batchPC (pieces g) = 615 := by
  rw [pieces,FlagGate.call]
  change 300+(program 300).length = _
  rw [length]

theorem update_entry (g : Parts) (S : Program) :
    FlagImage.updatePC (pieces g) S = 842 + 16*S.length := by
  rw [FlagImage.updatePC,call,BatchPick.length]; omega

/-- Explicit placement of the real SVP batch under the same public compiler.
A proof that the site is reached additionally requires a positive input rank. -/
theorem site (g : Parts) (c : Schedule) (S Z : Program) :
    Guest.Placed (link g c S Z) 615 (BatchPick.program 615 S) := by
  have full := (Ports.suffix c (ColumnGate.prepend (FlagImage.body (pieces g)) c S Z)).1
  have rest := full.right
  rw [ColumnRAM.code_length] at rest
  have loc := (FlagImage.split (p:=pieces g) (H:=link g c S Z) (c:=c) (S:=S) (Z:=Z) rest).1.batch
  rw [call] at loc
  exact loc

variable {m n : ℕ} {A : Basis m n} {t : Fin m → ℚ} {H S : Program}
    {c : Schedule} {growth post : Cost} {g : Parts}

/-- The task receives the actual row, the previous bank, and the entry state.
It must physically apply the pivot and size pass, update the header and
compute the next clean frontier. The assembler executes the back edge. -/
def Update (g : Parts) (H S : Program) (c : Schedule) (b : Budget)
    (A : Basis m n) (t : Fin m → ℚ) : Prop :=
  ∀ (x : Tapes n) (i : Fin n) a s z batch,
    FlagImage.resident c A t x i.val a s →
    a.free ≤ FlagImage.reached b.grow n (cvpBits A t).length i.val →
    Picked (pieces g) S b A t x i a s z batch →
    Guest.Placed H (842+16*S.length) (g.update (842+16*S.length)) →
    ∃ u r, Local H z u (b.post n (cvpBits A t).length) ∧
      u.pc = 842+16*S.length+(g.update (842+16*S.length)).length ∧
      FlagImage.resident c A t (record x i batch) (i.val+1) r u ∧
      r.free ≤ a.free+b.grow n (cvpBits A t).length

theorem kernel (full : LinearIndependent ℚ A.col)
    (update : Update g H S c (budget c growth post) A t) :
    Kernel (pieces g) H S c (budget c growth post) A t := by
  constructor
  · intro x i a s data cap live wf pc here
    rw [head] at pc here
    obtain ⟨v,move,atPC,keep,low,high,vec,mat,ready⟩ := joined (H:=H) full data cap
      (Nat.le_add_right ..) le_rfl live wf pc here
    exact ⟨v,slots a m n i.val (svpBits (query A x i)).length,move,
      atPC.trans (call g).symm,keep,low,high,vec,mat,ready⟩
  · intro x i a s z batch data cap pick here
    rw [update_entry] at here
    unfold FlagImage.repeatPC
    rw [update_entry]
    exact update x i a s z batch data cap pick here

def Pending (g : Parts) : Prop :=
  ∀ {c : Schedule} {S Z : Program} {ρ δ : ℝ},
    Fits c ρ δ → ∀ hs : Spec.ExactSVP S ρ, Spec.Triangle Z δ →
    ∀ T K, 0 < (K:ℕ) → (∀ P : ℕ, 2 ≤ P → ((T P:ℕ):ℝ) ≤ K * (P:ℝ)^((3:ℝ)-δ)) →
    Signed.Calls Z T →
    ∃ growth post : Cost, HasRate growth 0 ∧ HasRate post 0 ∧
      (∀ m n, ∀ A : Basis m n, ∀ t : Fin m → ℚ, LinearIndependent ℚ A.col →
        Update g (link g c S Z) S c (budget c growth post) A t) ∧
      ∃ lo hi F fee fields, HasRate lo 0 ∧ HasRate hi (1-alpha c) ∧ HasRate F 0 ∧
        HasRate fee 0 ∧ HasRate fields 0 ∧
        SearchFork.Build g.fork c S Z (Rect.cost hs) T (budget c growth post) lo hi F ∧
        SearchFork.Return g.push (link g c S Z) (SearchFork.atPush g.fork c S Z) F fee fields

theorem quantitative (h : Pending g) : Public.QuantitativeReduction (link g) := by
  apply SearchFork.quantitative
  intro c S Z ρ δ fit hs hz T K pos rateZ calls
  obtain ⟨growth,post,hg,hp,update,tail⟩ := h fit hs hz T K pos rateZ calls
  have bd := bounds c hg hp
  exact ⟨reserve growth,fee (ceiling growth),post,bd.reserve,bd.pre,hp,
    fun m n A t full => kernel full (update m n A t full),tail⟩

theorem reduction (h : Pending g) : Spec.Reduction (link g) :=
  Public.QuantitativeReduction.reduction (quantitative h)

#print axioms link
#print axioms site
#print axioms kernel
#print axioms quantitative
#print axioms reduction
end CVPRelease.ProjectBatch
