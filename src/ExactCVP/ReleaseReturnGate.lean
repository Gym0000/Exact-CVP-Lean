import ExactCVP.ReleaseProjectKernel
import ExactCVP.ReleaseTransport

/-!
# One shared original-basis transport, followed by public output and halt

The two search arms supply only the actual reduced-coordinate row, the
change matrix and their descriptor registers. Their support laws imply
the operand bounds for the final multiplication, on all paths.
-/
namespace CVPRelease.ReturnGate
open LinftySVP.Algorithm (Program)
open CVP.Parameters (Cost HasRate Schedule Fits alpha)
open Spec (Basis)
open ResultBits (digits)
open Transport (fieldBound overhead)

structure Parts where
  update : ℕ → Program
  arms : SearchFork.Arms

def build (g : Parts) : ProjectBatch.Parts := ⟨g.update,g.arms,Transport.program⟩
def link (g : Parts) : Spec.Builder := ProjectBatch.link (build g)
def atPush (g : Parts) (c : Schedule) (S Z : Program) :=
  SearchFork.atPush (build g).fork c S Z

def clock (F : Cost) (pc : ℕ) : Cost := fun n L => overhead L (digits L) (F n L) pc.size
def fields (F : Cost) : Cost := fun n L => fieldBound L (F n L)

variable {g : Parts} {c : Schedule} {H S Z : Program} {F : Cost} {pc : ℕ}

theorem room (g : Parts) (c : Schedule) (S Z : Program) :
    (link g c S Z).length = atPush g c S Z + 54 + 120 := by
  let p := ProjectBatch.pieces (build g)
  have eq := SearchFork.endPC (build g).fork c S Z
  change 192+(ColumnGate.prepend (FlagImage.body p) c S Z).length =
    atPush g c S Z + (Transport.program (atPush g c S Z)).length at eq
  rw [Transport.program_length] at eq
  change (ColumnGate.link (FlagImage.body p) c S Z).length = _
  change (Ports.image c (ColumnGate.prepend (FlagImage.body p) c S Z)).length = _
  rw [Ports.length]
  omega

theorem returned (H : Program) (F : Cost) (pc : ℕ) :
    SearchFork.Return Transport.program H pc F (clock F pc) (fields F) := by
  intro n L C v z hn out start place small value
  obtain ⟨u,src,dst,hu,hv,hc,he,size,rank,wire,mat,vec,dest,coeff,row⟩ := out.place
  have input : Transport.Entry L (digits L) u src dst C v z.mem :=
    ⟨rank,wire,mat,vec,dest,hn,hu,hv,hc,he,coeff,row,small,value⟩
  have loc : Guest.Placed H z.pc (Transport.program z.pc) := by rw [start]; exact place
  obtain ⟨s,run⟩ := Transport.placed input out.live loc
  have time := run.time_bound
  rw [start] at time
  have le : overhead L (digits L) dst.size pc.size ≤ clock F pc n L := by
    rw [clock,Transport.overhead_eq,Transport.overhead_eq]
    gcongr
  obtain ⟨a,p,lo,endV,len,field,flag,ptr,count,base,cells⟩ := run.row.buffer
  have cap : p.size ≤ fields F n L := field.trans
    (Nat.add_le_add_right (Nat.add_le_add_right size _) _)
  refine ⟨s,⟨⟨Transport.ticks n,(Transport.ticks_le hn ..).trans le,run.run_eq⟩,
    time.trans (Nat.add_le_add_left le _),run.live⟩,?_,run.live,a,p,lo,endV,len,cap,
    flag,ptr,count,base,cells⟩
  rw [run.pc,start,Transport.program_length]

theorem rates (h : HasRate F 0) (pc : ℕ) :
    HasRate (clock F pc) 0 ∧ HasRate (fields F) 0 :=
  ⟨Transport.overhead_rate ResultBits.digits_rate h (LinkRate.const_rate pc.size),
    Transport.fieldBound_rate h⟩

/-- At this boundary the deterministic update and the two case-specific
search implementations are the only constituent code parameters. -/
def Pending (g : Parts) : Prop :=
  ∀ {c : Schedule} {S Z : Program} {ρ δ : ℝ},
    Fits c ρ δ → ∀ hs : Spec.ExactSVP S ρ, Spec.Triangle Z δ →
    ∀ T K, 0 < (K:ℕ) → (∀ P : ℕ, 2 ≤ P → ((T P:ℕ):ℝ) ≤ K * (P:ℝ)^((3:ℝ)-δ)) →
    Signed.Calls Z T →
    ∃ growth post : Cost, HasRate growth 0 ∧ HasRate post 0 ∧
      (∀ m n, ∀ A : Basis m n, ∀ t : Fin m → ℚ, LinearIndependent ℚ A.col →
        ProjectBatch.Update (build g) (link g c S Z) S c (ProjectBatch.budget c growth post) A t) ∧
      ∃ lo hi F, HasRate lo 0 ∧ HasRate hi (1-alpha c) ∧ HasRate F 0 ∧
        SearchFork.Build (build g).fork c S Z (Rect.cost hs) T (ProjectBatch.budget c growth post)
          lo hi F

theorem quantitative (h : Pending g) : Public.QuantitativeReduction (link g) := by
  apply ProjectBatch.quantitative
  intro c S Z ρ δ fit hs hz T K pos rateZ calls
  obtain ⟨growth,post,hg,hp,update,lo,hi,F,hl,hh,hF,search⟩ := h fit hs hz T K pos rateZ calls
  have bound := rates hF (atPush g c S Z)
  exact ⟨growth,post,hg,hp,update,lo,hi,F,_,_,hl,hh,hF,bound.1,bound.2,search,returned (link g c S Z) F (atPush g c S Z)⟩

theorem reduction (h : Pending g) : Spec.Reduction (link g) :=
  Public.QuantitativeReduction.reduction (quantitative h)

#print axioms link
#print axioms room
#print axioms returned
#print axioms rates
#print axioms quantitative
#print axioms reduction
end CVPRelease.ReturnGate
