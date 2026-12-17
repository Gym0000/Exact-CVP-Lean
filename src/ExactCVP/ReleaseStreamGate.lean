import ExactCVP.ReleaseStreamCharge
import ExactCVP.ReleaseGridOrder

/-! # One shared movement prefix before every grid call

The stochastic first part of the large arm is fixed here. Every
possible list, including those from failed guest answers, is passed to
a continuation whose machine distribution must be the chronological
grid law on that same list.
-/
namespace CVPRelease.StreamGate
open LinftySVP.Algorithm (Program State)
open CVP.Parameters (Cost Schedule Fits HasRate alpha)
open Spec (Basis cvpBits Coeff)
open Greedy (Tapes replay)
open FlagImage (Stage)
open LargeGate (Main link)
open MainParts (large beginAt endAt)
open MoveLaunch (front)
open MoveLimits (count exponent height)
open BasisGrid (rowBase)
open CountGate (output)
open CVPRelease.Flow (Exit)

def active (tail : Main) : Main :=
  fun c S Z pc => MoveBank.program S pc ++ tail c S Z (pc+(MoveBank.program S pc).length)
def image (tail : Main) := large front (active tail)
def compile (tail : Main) := link (image tail)
def first (S : Program) := 3754+32*S.length
def finish (tail : Main) (c : Schedule) (S Z : Program) :=
  first S + (tail c S Z (first S)).length

theorem address (c : Schedule) (S : Program) :
    beginAt front c S + (MoveBank.program S (beginAt front c S)).length = first S := by
  rw [MoveLaunch.first,MoveBank.length,first];omega

theorem end_eq (tail : Main) (c : Schedule) (S Z : Program) :
    endAt front (active tail) c S Z = finish tail c S Z := by
  rw [endAt,active,List.length_append,← Nat.add_assoc,address,finish]

theorem length (tail : Main) (c : Schedule) (S Z : Program) :
    (compile tail c S Z).length = 3754 + 32*S.length +
      (tail c S Z (3754+32*S.length)).length + 174 := by
  rw [compile,image,LargeGate.length,MainParts.end_eq,end_eq]; rfl

variable {m n : ℕ} {A : Basis m n} {t : Fin m → ℚ} {x : Tapes n}
  {c : Schedule} {s : State} {S Z H : Program} {ρ δ : ℝ} {tail : Main}

def Ready (c : Schedule) (A : Basis m n) (t : Fin m → ℚ) (x : Tapes n)
    (us : List (Coeff n)) (z : State) :=
  ∃ a s, MoveLaunch.Ready c A t x a s ∧
    MoveBank.Result (replay A x n).basis (rowBase a m n) (output A x a)
      (count A x c) (height A x) s us z

theorem run (full : LinearIndependent ℚ A.col) (hs : Spec.ExactSVP S ρ)
    (r : MoveLaunch.result c A t x s) (live : s.halted = false)
    (wf : LinftySVP.Algorithm.WellFormed s) (pc : s.pc = beginAt front c S)
    (site : Guest.Placed H s.pc (MoveBank.program S s.pc)) :
    let L := (cvpBits A t).length
    ∃ μ, Stage H s (StreamCharge.budget c S (Rect.cost hs) (beginAt front c S) n L)
      (ForestInput.moving (replay A x n).basis RecPlan.fair (NetCall.service S (Rect.cost hs)) c 4)
      (fun us z => z.pc = first S ∧ Ready c A t x us z) μ := by
  intro L
  obtain ⟨a,h⟩ := r
  have rep := GramRebase.at_stage t x full n
  obtain ⟨μ,act⟩ := MoveBank.execute hs (Greedy.replay_represents A x full n).independent
    rep.pos rep.entry h.entry rfl rfl (c:=c) rfl live wf site
  have stop := SearchFork.weaken act (StreamCharge.paid full h S (Rect.cost hs) s.pc)
  rw [pc] at stop
  refine ⟨μ,stop.segment,stop.law,?_⟩
  intro y hy
  obtain ⟨⟨pos,out⟩,time⟩ := stop.post y hy
  exact ⟨⟨pos.trans (address ..),a,s,h,out⟩,time⟩

noncomputable def walk (A : Basis m n) (t : Fin m → ℚ) (c : Schedule)
    (Z : Program) (T : ℕ → ℕ) (us : List (Coeff n)) :=
  (FirstFold.seqP (GridOrder.turns A t c us (GridSolve.search A t c Z T))).map (CleanList.choose A t)

theorem law (A : Basis m n) (t : Fin m → ℚ) (c : Schedule) (S Z : Program)
    (U : Cost) (T : ℕ → ℕ) :
    Prepared.law A t c S Z U T =
      (ForestInput.moving A RecPlan.fair (NetCall.service S U) c 4).bind (walk A t c Z T) := by
  change PMF.bind _ (fun us => GridSolve.walk A t RecPlan.fair c us (GridSolve.search A t c Z T)) = _
  exact congrArg (PMF.bind _) (funext fun us => GridOrder.order A t c us _)

def Pending (tail : Main) : Prop :=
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
    ∀ z, Ready c A t x us z → z.pc = first S →
      Guest.Placed (compile tail c S Z) z.pc (tail c S Z z.pc) →
    let L := (cvpBits A t).length
    ∃ ν, Stage (compile tail c S Z) z (hi n L) (walk (replay A x n).basis t c Z T us)
      (SearchFork.reached (finish tail c S Z) L (F n L) (replay A x n).change) ν

theorem needed (h : Pending tail) :
    MainParts.Pending front MoveLaunch.result (active tail) := by
  intro c S Z ρ δ fit hs hz T K pos zrate calls
  obtain ⟨hi,F,rate,width,go⟩ := h fit hs hz T K pos zrate calls
  have stream := StreamCharge.rate fit (Rect.cost_rate hs) S (beginAt front c S)
  refine ⟨_,F,stream.add rate,width,?_⟩
  intro m n main A t full x hx s before live wf pc pl L
  unfold active at pl
  obtain ⟨μ,step⟩ := run full hs before live wf pc (Compile.placed_left pl)
  have site := Compile.placed_right pl
  rw [pc,address] at site
  rw [law,end_eq]
  apply step.follow
  intro z hz ready
  have visible : z.value ∈ (ForestInput.moving (replay A x n).basis RecPlan.fair
      (NetCall.service S (Rect.cost hs)) c 4).support := by
    rw [← step.law]
    exact (PMF.mem_support_map_iff ..).mpr ⟨_,hz,rfl⟩
  exact go m n main A t full x hx z.value visible z.state ready.2 ready.1
    (by rw [ready.1];exact site)

theorem discharge (h : Pending tail) : LargeGate.Pending (image tail) :=
  MainParts.discharge MoveLaunch.assembled (needed h)

theorem quantitative (h : Pending tail) : Public.QuantitativeReduction (compile tail) :=
  LargeGate.quantitative (discharge h)

theorem reduction (h : Pending tail) : Spec.Reduction (compile tail) :=
  LargeGate.reduction (discharge h)

#print axioms compile
#print axioms length
#print axioms run
#print axioms law
#print axioms needed
#print axioms discharge
#print axioms quantitative
#print axioms reduction
end CVPRelease.StreamGate
