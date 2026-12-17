import ExactCVP.ReleaseNativeRate
import ExactCVP.ReleaseMainPrice

/-! # Composing deterministic preparation in front of the large random search -/
namespace CVPRelease.MainParts
open LinftySVP.Algorithm (Program State WellFormed)
open CVP.Parameters (Cost Schedule Fits HasRate alpha)
open Spec (Basis cvpBits)
open Greedy (Tapes replay)
open FlagImage (Local Stage)
open LargeGate (Main link entry)

abbrev Code := Schedule → ℕ → Program
abbrev Predicate :=
  ∀ {m n : ℕ}, Schedule → Basis m n → (Fin m → ℚ) → Tapes n → State → Prop
abbrev Price := Schedule → ℕ → Cost

variable {m n pc : ℕ} {A : Basis m n} {t : Fin m → ℚ} {x : Tapes n}
    {s : State} {c : Schedule} {S Z H : Program} {a b d : Predicate}
    {p r : Code} {f g : Price} {tail : Main}

def initial : Predicate := fun {_ n} c A t x s => ∃ a, FlagImage.resident c A t x n a s ∧
  a.free ≤ Update.ceiling n (cvpBits A t).length

structure Verified (p : Code) (a b : Predicate) (f : Price) : Prop where
  rate : ∀ c pc, HasRate (f c pc) 0
  placed : ∀ {m n : ℕ} {H : Program} {c : Schedule} {A : Basis m n} {t : Fin m → ℚ}
    {x : Tapes n} {s : State}, Regime.main c n = true → LinearIndependent ℚ A.col →
    a c A t x s → s.halted = false → WellFormed s → Guest.Placed H s.pc (p c s.pc) →
    ∃ z, Local H s z (f c s.pc n (cvpBits A t).length) ∧
      z.pc = s.pc + (p c s.pc).length ∧ b c A t x z

def append (p r : Code) : Code := fun c pc => p c pc ++ r c (pc+(p c pc).length)
def sum (p : Code) (f g : Price) : Price :=
  fun c pc n L => f c pc n L + g c (pc+(p c pc).length) n L

theorem Verified.thenDo (u : Verified p a b f) (v : Verified r b d g) :
    Verified (append p r) a d (sum p f g) := by
  refine ⟨fun c pc => (u.rate c pc).add (v.rate c _),?_⟩
  intro m n H c A t x s main full inp live wf here
  unfold append at here
  obtain ⟨y,first,loc,out⟩ := u.placed main full inp live wf (Compile.placed_left here)
  have site := Compile.placed_right here
  rw [← loc] at site
  obtain ⟨z,second,loc',res⟩ := v.placed main full out first.live (first.well wf) site
  rw [loc] at second loc'
  exact ⟨z,first.join second,by rw [append,List.length_append,loc',Nat.add_assoc],res⟩

def large (p : Code) (tail : Main) : Main :=
  fun c S Z pc => p c pc ++ tail c S Z (pc+(p c pc).length)

def beginAt (p : Code) (c : Schedule) (S : Program) :=
  entry S + (p c (entry S)).length

def endAt (p : Code) (tail : Main) (c : Schedule) (S Z : Program) :=
  beginAt p c S + (tail c S Z (beginAt p c S)).length

theorem end_eq (p : Code) (tail : Main) (c : Schedule) (S Z : Program) :
    LargeGate.finish (large p tail) c S Z = endAt p tail c S Z := by
  rw [LargeGate.finish,large,List.length_append,endAt,beginAt,Nat.add_assoc]

/-- The remaining random search must be implemented at its actual address.
No preparation, precomputed width, or good event is postulated. -/
def Pending (p : Code) (b : Predicate) (tail : Main) : Prop :=
  ∀ {c : Schedule} {S Z : Program} {ρ δ : ℝ},
    Fits c ρ δ → ∀ hs : Spec.ExactSVP S ρ, Spec.Triangle Z δ →
    ∀ T K, 0 < (K:ℕ) → (∀ P : ℕ, 2 ≤ P → ((T P:ℕ):ℝ) ≤ K * (P:ℝ)^((3:ℝ)-δ)) →
    Signed.Calls Z T →
    ∃ hi F : Cost, HasRate hi (1-alpha c) ∧ HasRate F 0 ∧
    ∀ m n, Regime.main c n = true → ∀ A : Basis m n, ∀ t : Fin m → ℚ,
    LinearIndependent ℚ A.col →
    ∀ x ∈ (Greedy.history A (Driver.rounds n) S (Rect.cost hs) n).support,
    ∀ s, b c A t x s → s.halted = false → WellFormed s → s.pc = beginAt p c S →
      Guest.Placed (link (large p tail) c S Z) s.pc (tail c S Z s.pc) →
    let L := (cvpBits A t).length
    ∃ ν, Stage (link (large p tail) c S Z) s (hi n L)
      (Prepared.law (replay A x n).basis t c S Z (Rect.cost hs) T)
      (SearchFork.reached (endAt p tail c S Z) L (F n L) (replay A x n).change) ν

theorem discharge (front : Verified p initial b f) (h : Pending p b tail) :
    LargeGate.Pending (large p tail) := by
  intro c S Z ρ δ fit hs hz T K pos order calls
  obtain ⟨hi,F,time,space,act⟩ := h fit hs hz T K pos order calls
  have rate := ((front.rate c (entry S)).raise (sub_nonneg.mpr fit.alpha_lt_one.le)).add time
  refine ⟨_,F,rate,space,?_⟩
  intro m n main A t full x hx s ready start pl L
  obtain ⟨a,data,room⟩ := ready.stored
  have inp : initial c A t x s := ⟨a,data,SmallArm.cap room⟩
  unfold large at pl
  obtain ⟨u,mv,pc,ret⟩ := front.placed main full inp ready.live ready.well (Compile.placed_left pl)
  have site := Compile.placed_right pl
  rw [← pc] at site
  rw [start] at mv pc
  obtain ⟨ν,done⟩ := act m n main A t full x hx u ret mv.live (mv.well ready.well) pc site
  rw [end_eq]
  exact done.before mv

theorem quantitative (front : Verified p initial b f) (h : Pending p b tail) :
    Public.QuantitativeReduction (link (large p tail)) :=
  LargeGate.quantitative (discharge front h)

#print axioms large
#print axioms append
#print axioms Verified.thenDo
#print axioms discharge
#print axioms quantitative
end CVPRelease.MainParts
