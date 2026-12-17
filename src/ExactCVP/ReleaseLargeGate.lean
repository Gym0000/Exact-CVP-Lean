import ExactCVP.ReleaseSmallArm
import ExactCVP.ReleaseGreedyComplete

/-! # A single remaining physical branch of the release compiler

All deterministic work before and after the searches, the full adaptive
SVP loop, the exceptional search, and both branch instructions are fixed.
The large program is only required on actual main-rank inputs and must
pay for every path, including failed greedy calls and table timeouts.
-/
namespace CVPRelease.LargeGate
open LinftySVP.Algorithm (State Program)
open CVP.Parameters (Schedule Cost HasRate Fits alpha)
open Spec (Basis cvpBits)
open Greedy (Tapes replay)
open FlagImage (Local Stage)
open SearchFork (Input Output)
open MixedRadix (restricted restricted_eq)

abbrev Main := Schedule → Program → Program → ℕ → Program

def arms (big : Main) : SearchFork.Arms := ⟨SmallArm.program,big⟩
def link (big : Main) : Spec.Builder := GreedyGate.link (arms big)
def entry (S : Program) := 2146 + 16*S.length
def finish (big : Main) (c : Schedule) (S Z : Program) :=
  entry S + (big c S Z (entry S)).length

theorem atFork (big : Main) (S : Program) :
    SearchFork.atFork (GreedyGate.pieces (arms big)).fork S = GreedyGate.next S :=
  GreedyGate.exit (arms big) S

theorem atMain (big : Main) (S : Program) :
    SearchFork.largePC (arms big) (GreedyGate.next S) = entry S := by
  simp only [SearchFork.largePC,arms,GreedyGate.next,SmallArm.length,entry]; omega

theorem returned (big : Main) (c : Schedule) (S Z : Program) :
    SearchFork.finish (arms big) c S Z (GreedyGate.next S) = finish big c S Z := by
  rw [SearchFork.finish,atMain]; rfl

theorem length (big : Main) (c : Schedule) (S Z : Program) :
    (link big c S Z).length = finish big c S Z + 174 := by
  rw [link,GreedyGate.length,SearchFork.code_end,returned]

def envelope (c : Schedule) (F : Cost) : Cost :=
  fun n L => restricted c SmallPrice.space n L + F n L
def fee (c : Schedule) (S : Program) :=
  restricted c (SmallPrice.cost (GreedyGate.next S+1))

variable {c : Schedule} {big : Main} {H S Z : Program} {U F hi : Cost}
    {T : ℕ → ℕ} {m n L : ℕ} {A : Basis m n} {t : Fin m → ℚ}
    {ρ δ : ℝ} {x : Tapes n} {s : State}

theorem larger {f g : ℕ} {v : Spec.Coeff n} {D : Tiny.Change n}
    (out : Output L f D v s) (le : f ≤ g) : Output L g D v s := by
  obtain ⟨a,b,d,lo,hb,hc,hd,h,tail⟩ := out.place
  exact ⟨out.live,out.well,a,b,d,lo,hb,hc,hd,h.trans le,tail⟩

theorem small (S : Program) (F : Cost) (full : LinearIndependent ℚ A.col)
    (guard : Regime.main c n = false) (ready : Input (Update.plan c S) c A t x s)
    (start : s.pc = GreedyGate.next S+1)
    (here : Guest.Placed H s.pc (SmallArm.program s.pc)) :
    let L := (cvpBits A t).length
    ∃ z, Local H s z (fee c S n L) ∧ z.pc = GreedyGate.next S+1+541 ∧
      Output L (envelope c F n L) (replay A x n).change (Reduced.small (replay A x n).basis t) z := by
  intro L
  obtain ⟨z,path,pc,ans⟩ := SmallArm.execute full ready here
  rw [start] at path pc
  rw [fee,restricted_eq _ guard,envelope,restricted_eq _ guard]
  exact ⟨z,path,pc,larger ans (Nat.le_add_right ..)⟩

def Realizes (big : Main) (c : Schedule) (S Z : Program) (U : Cost)
    (T : ℕ → ℕ) (hi F : Cost) : Prop :=
  ∀ m n, Regime.main c n = true → ∀ A : Basis m n, ∀ t : Fin m → ℚ,
    LinearIndependent ℚ A.col →
    ∀ x ∈ (Greedy.history A (Driver.rounds n) S U n).support,
    ∀ s, Input (Update.plan c S) c A t x s → s.pc = entry S →
      Guest.Placed (link big c S Z) s.pc (big c S Z s.pc) →
    let L := (cvpBits A t).length
    ∃ ν, Stage (link big c S Z) s (hi n L) (Prepared.law (replay A x n).basis t c S Z U T)
      (SearchFork.reached (finish big c S Z) L (F n L) (replay A x n).change) ν

theorem build (h : Realizes big c S Z U T hi F) :
    SearchFork.Build (GreedyGate.pieces (arms big)).fork c S Z U T (Update.plan c S)
      (fee c S) hi (envelope c F) := by
  intro m n A t full x hx L
  rw [atFork]
  constructor
  · intro guard s ready pc here
    change ∃ z, Local _ _ z _ ∧ z.pc = GreedyGate.next S + 1 +
      (SmallArm.program (GreedyGate.next S+1)).length ∧ _
    rw [SmallArm.length]
    exact small S F full guard ready pc here
  · intro guard s ready pc here
    change s.pc = SearchFork.largePC (arms big) (GreedyGate.next S) at pc
    rw [atMain] at pc
    obtain ⟨ν,act⟩ := h m n guard A t full x hx s ready pc here
    have eq : envelope c F n L = F n L := by simp [envelope,restricted,guard]
    change ∃ ν, Stage _ _ _ _ (SearchFork.reached
      (SearchFork.finish (arms big) c S Z (GreedyGate.next S)) L
        (envelope c F n L) (replay A x n).change) ν
    rw [returned,eq]; exact ⟨ν,act⟩

def Pending (big : Main) : Prop :=
  ∀ {c : Schedule} {S Z : Program} {ρ δ : ℝ},
    Fits c ρ δ → ∀ hs : Spec.ExactSVP S ρ, Spec.Triangle Z δ →
    ∀ T K, 0 < (K:ℕ) → (∀ P : ℕ, 2 ≤ P → ((T P:ℕ):ℝ) ≤ K * (P:ℝ)^((3:ℝ)-δ)) →
    Signed.Calls Z T →
    ∃ hi F, HasRate hi (1-alpha c) ∧ HasRate F 0 ∧ Realizes big c S Z (Rect.cost hs) T hi F

theorem quantitative (h : Pending big) : Public.QuantitativeReduction (link big) := by
  apply GreedyGate.quantitative
  intro c S Z ρ δ fit hs hz T K pos rateZ calls
  obtain ⟨hi,F,time,size,imp⟩ := h fit hs hz T K pos rateZ calls
  exact ⟨fee c S,hi,envelope c F,SmallPrice.rate fit _,time,
    HasRate.add (SmallPrice.space_rate fit) size,build imp⟩

theorem reduction (h : Pending big) : Spec.Reduction (link big) :=
  Public.QuantitativeReduction.reduction (quantitative h)

#print axioms link
#print axioms length
#print axioms small
#print axioms build
#print axioms quantitative
#print axioms reduction
end CVPRelease.LargeGate
