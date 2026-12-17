import ExactCVP.ReleaseRoundStartReady

/-! # The installed table-first prefix and the residual continuation -/
namespace CVPRelease.RoundStart

open LinftySVP.Algorithm (Memory State Program run WellFormed bits)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff cvpBits)
open CVP.Parameters (Schedule Cost Fits HasRate)
open Greedy (Tapes replay)

open CVP.Parameters (alpha)
open LargeGate (Main)
open FlagImage (Stage Local)
variable {m n p q f : ℕ} {B A : Basis m n} {t : Fin m → ℚ} {s a b z : State}
    {P : Program} {c : Schedule} {x : Tapes n} {us : List (Coeff n)}

/-- The table is built by the enclosing compiler before this code starts. -/
def route (body : Main) : Main :=
  fun c S Z pc => program pc ++ body c S Z (pc + 247)

def compile (body : Main) : Spec.Builder := TrialTable.compile (route body)
def start (S : Program) := TrialTable.start S + 247
def finish (body : Main) (c : Schedule) (S Z : Program) :=
  start S + (body c S Z (start S)).length

theorem start_eq (S : Program) :
    start S = TrialTable.start S + (program (TrialTable.start S)).length ∧
    start S = 4629 + 32*S.length := by
  rw [length,start,TrialTable.start]
  omega

theorem end_eq (body : Main) (c : Schedule) (S Z : Program) :
    TrialTable.finish (route body) c S Z = finish body c S Z := by
  rw [TrialTable.finish,route,List.length_append,length,← Nat.add_assoc]
  rfl

theorem compile_length (body : Main) (c : Schedule) (S Z : Program) :
    (compile body c S Z).length = finish body c S Z + 174 := by
  rw [compile,TrialTable.length,end_eq]

theorem placement (body : Main) (c : Schedule) (S Z : Program) :
    let H := compile body c S Z
    let pc := TrialTable.start S
    Guest.Placed H (TrialGate.start S) (TrialTable.program (TrialGate.start S)) ∧
    Guest.Placed H pc (program pc) ∧
    Guest.Placed H pc (ColdCache.program pc) ∧
    Guest.Placed H (pc+239) (TurnStack.code (block TurnStack.init) (pc+239)) ∧
    Guest.Placed H (pc+242) (Transfers.program links (pc+242)) ∧
    Guest.Placed H (start S) (body c S Z (start S)) := by
  have full := TrialTable.site (route body) c S Z
  unfold route at full
  have here := Compile.placed_left full
  obtain ⟨cache,root,bank⟩ := sites here
  have last := Compile.placed_right full
  rw [length] at last
  exact ⟨TrialTable.table_site (route body) c S Z,here,cache,root,bank,last⟩

theorem installed (body : Main) (S Z : Program) (full : LinearIndependent ℚ A.col)
    (r : TrialTable.Ready c A t x us s) (pc : s.pc = TrialTable.start S) :
    let H := compile body c S Z
    ∃ z, Transition H c A t x us s z ∧
      Local H s z (price c (TrialTable.start S) n (cvpBits A t).length) ∧
      z.pc = start S ∧ Guest.Placed H z.pc (body c S Z z.pc) ∧
      ∀ T, TrialTable.walk (replay A x n).basis t z.mem c Z T =
        TrialTable.walk (replay A x n).basis t s.mem c Z T := by
  intro H
  obtain ⟨_,site,_,_,_,last⟩ := placement body c S Z
  obtain ⟨z,e⟩ := execute (P := H) full r (by rw [pc]; exact site)
  have loc : z.pc = start S := by rw [e.pc,pc,start]
  exact ⟨z,e,by rw [← pc]; exact e.path,loc,by rw [loc]; exact last,e.law Z⟩

/-- Two consecutive physical runs with their exact deterministic fuel.
There is just one table allocation and 226 is set to the end of that table. -/
theorem from_positions (body : Main) (S Z : Program) (full : LinearIndependent ℚ A.col)
    (r : Positions.Ready c A t x us s) (pc : s.pc = TrialGate.start S) :
    let H := compile body c S Z
    let B := (replay A x n).basis
    let L := (cvpBits A t).length
    ∃ y z, TrialTable.Execution B c us (s.mem 131).toNat H s y ∧
      Transition H c A t x us y z ∧
      run H (TrialTable.duration B c + ticks m n) s = PMF.pure z ∧
      Local H s z (TrialTable.price c (TrialGate.start S) n L +
        price c (TrialTable.start S) n L) ∧
      z.pc = start S ∧ Guest.Placed H z.pc (body c S Z z.pc) ∧
      z.mem 150 = s.mem 212 ∧ z.mem 226 = y.mem 212 ∧
      ∀ T, TrialTable.walk B t z.mem c Z T = Positions.walk B t s.mem c Z T := by
  intro H B L
  obtain ⟨y,pre,loc,ready,_,tab,eq⟩ := TrialTable.installed (route body) S Z full r pc
  obtain ⟨z,e,post,here,site,law⟩ := installed body S Z full ready loc
  have first : run H (TrialTable.duration B c) s = PMF.pure y := tab.placed.law
  obtain ⟨_,_,path⟩ := e.physical
  exact ⟨y,z,tab,e,by rw [LinftySVP.Algorithm.run_add,first,PMF.pure_bind,path.deterministic],
    pre.join post,here,site,e.output.toFrame.descriptors.1.trans
      (tab.image.out.base.trans tab.free.symm),e.output.cols.trans e.output.before.symm,
    fun T => (law T).trans (eq T)⟩

/-- Remaining public obligation. The consumer starts on the actual
post-cache RAM, with the original history and sample support witnesses. -/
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
      (TrialTable.walk (replay A x n).basis t z.mem c Z T)
      (SearchFork.reached (finish body c S Z) L (F n L) (replay A x n).change) ν

variable {body : Main}

theorem needed (h : Pending body) : TrialTable.Pending (route body) := by
  intro c S Z ρ δ fit hs hz T K pos rateZ calls
  obtain ⟨hi,F,time,space,consumer⟩ := h fit hs hz T K pos rateZ calls
  have pre := (rate fit (TrialTable.start S)).raise (sub_nonneg.mpr fit.alpha_lt_one.le)
  refine ⟨_,F,pre.add time,space,?_⟩
  intro m n main A t full x history us moves s input pc _ L
  obtain ⟨z,e,path,loc,site,law⟩ := installed body S Z full input pc
  obtain ⟨ν,paid⟩ := consumer m n main A t full x history us moves z e.post loc site
  rw [end_eq,← law T]
  exact paid.before path

theorem quantitative (h : Pending body) : Public.QuantitativeReduction (compile body) :=
  TrialTable.quantitative (needed h)

theorem reduction (h : Pending body) : Spec.Reduction (compile body) :=
  Public.QuantitativeReduction.reduction (quantitative h)

#print axioms route
#print axioms compile
#print axioms start
#print axioms finish
#print axioms start_eq
#print axioms placement
#print axioms installed
#print axioms from_positions
#print axioms needed
#print axioms quantitative
#print axioms reduction
end CVPRelease.RoundStart
