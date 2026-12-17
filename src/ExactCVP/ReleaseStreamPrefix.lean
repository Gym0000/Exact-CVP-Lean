import ExactCVP.ReleaseStreamRead

/-!
# A charged public run through the shared movement table

The component starts at the actual input tape. The program counter in
the postcondition is literally the next site in every linked driver.
No triangle program, guest response, or subsequent grid search needs to
satisfy a hypothesis.
-/
namespace CVPRelease.StreamPrefix
open LinftySVP.Algorithm (Program State Memory init loadBits)
open CVP.Parameters (Schedule Cost HasRate Fits alpha)
open Spec (Basis cvpBits Coeff)
open Greedy (Tapes replay)
open FlagImage (Stage Local)
open CVPRelease.Flow (Exit)
open LargeGate (Main arms)
open MainParts (beginAt)
open StreamGate (image compile first samples read)
open MoveLaunch (front)

abbrev Result (n : ℕ) := Tapes n × List (Coeff n)

def preparation := MainParts.sum CountGate.front
  (MainParts.sum CanonGate.front (MainParts.sum GridGate.code GridGate.price CanonGate.price)
    CountGate.price) MoveLaunch.price

noncomputable def work (tail : Main) (c : Schedule) (S : Program) (U : Cost) : Cost :=
  fun n L => GreedyMachine.fee c S U n L +
    ((SearchFork.testPrice (arms (image tail)) (GreedyGate.next S) +
      preparation c (LargeGate.entry S) n L) +
      StreamCharge.budget c S U (beginAt front c S) n L)

variable {m n : ℕ} {A : Basis m n} {t : Fin m → ℚ} {x : Tapes n} {us : List (Coeff n)}
    {c : Schedule} {S Z : Program} {ρ δ : ℝ} {tail : Main} {s : State} {U : Cost}

theorem paid (fit : Fits c ρ δ) (hu : HasRate U ρ) (S : Program) (tail : Main) :
    HasRate (work tail c S U) (1-alpha c) := by
  have hr := sub_nonneg.mpr fit.alpha_lt_one.le
  have margin : ρ ≤ 1-alpha c := by
    linarith only [fit.preprocessing,fit.gamma_bounds.1,fit.margins.order.1,fit.margins.order.2]
  have grid : HasRate (preparation c (LargeGate.entry S)) 0 := MoveLaunch.assembled.rate _ _
  have enter := LinkRate.const_rate (SearchFork.testPrice (arms (image tail)) (GreedyGate.next S))
  exact (GreedyMachine.fee_rate c S hr (hu.raise margin)).add
    (((enter.add grid).raise hr).add (StreamCharge.rate fit hu S _))

noncomputable def draw (c : Schedule) (S : Program) (U : Cost) (A : Basis m n) (x : Tapes n) :=
  (ForestInput.moving (replay A x n).basis RecPlan.fair (NetCall.service S U) c 4).map (Prod.mk x)

noncomputable def law (c : Schedule) (S : Program) (U : Cost) (A : Basis m n) :=
  (Greedy.history A (Driver.rounds n) S U n).bind (draw c S U A)

def delivered (c : Schedule) (S : Program) (A : Basis m n) (t : Fin m → ℚ)
    (y : Result n) (z : State) :=
  z.pc = first S ∧ StreamGate.Ready c A t y.1 y.2 z

theorem branch (tail : Main) (Z : Program) (full : LinearIndependent ℚ A.col)
    (hs : Spec.ExactSVP S ρ) (main : Regime.main c n = true)
    (ready : GreedyMachine.Handed c S A t x s) :
    let L := (cvpBits A t).length
    ∃ μ, Stage (compile tail c S Z) s
      ((SearchFork.testPrice (arms (image tail)) (GreedyGate.next S) +
        preparation c (LargeGate.entry S) n L) +
        StreamCharge.budget c S (Rect.cost hs) (beginAt front c S) n L)
      (draw c S (Rect.cost hs) A x) (delivered c S A t) μ := by
  intro L
  have fork := (Native.locations (image tail) c S Z).1
  have input : SearchFork.Input (Update.plan c S) c A t x s :=
    ⟨ready.2.1,ready.2.2.1,ready.2.2.2.2⟩
  obtain ⟨u,guard,ok,pc⟩ := SearchFork.enter input fork ready.1
  rw [main,ite_eq_left rfl,LargeGate.atMain] at pc
  have site := fork.big
  rw [LargeGate.atMain,← pc] at site
  change Guest.Placed (compile tail c S Z) u.pc (front c u.pc ++
    StreamGate.active tail c S Z (u.pc+(front c u.pc).length)) at site
  obtain ⟨a,data,space⟩ := ok.stored
  have entry : MainParts.initial c A t x u := ⟨a,data,SmallArm.cap space⟩
  obtain ⟨v,prep,next,calculated⟩ := MoveLaunch.assembled.placed main full entry ok.live ok.well
    (Compile.placed_left site)
  have arm := Compile.placed_right site
  rw [← next] at arm
  rw [pc] at prep next
  obtain ⟨μ,stream⟩ := StreamGate.run full hs calculated prep.live (prep.well ok.well)
    next (Compile.placed_left arm)
  obtain ⟨ν,all⟩ := stream.before (guard.join prep)
  refine ⟨_,all.segment.map (Prod.mk x),?_,?_⟩
  · rw [PMF.map_comp,draw,← all.law,PMF.map_comp]; rfl
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    exact all.post z hz

theorem reach (tail : Main) (Z : Program) (full : LinearIndependent ℚ A.col)
    (t : Fin m → ℚ) (hc : 100000 ≤ c.q) (main : Regime.main c n = true)
    (hs : Spec.ExactSVP S ρ) :
    ∃ μ, Stage (compile tail c S Z) (init (loadBits (cvpBits A t)))
      (work tail c S (Rect.cost hs) n (cvpBits A t).length)
      (law c S (Rect.cost hs) A) (delivered c S A t) μ := by
  obtain ⟨μ,prefixRun⟩ := Native.prefixRun (image tail) Z full t hc hs
  exact prefixRun.follow (draw c S (Rect.cost hs) A)
    (fun _ _ ready => branch tail Z full hs main ready)

theorem placement (tail : Main) (Z : Program) (c : Schedule) (S : Program) :
    Guest.Placed (compile tail c S Z) (first S) (tail c S Z (first S)) := by
  have site := (Native.locations (image tail) c S Z).1.big
  rw [LargeGate.atMain] at site
  change Guest.Placed _ (LargeGate.entry S) (front c _ ++
    StreamGate.active tail c S Z (beginAt front c S)) at site
  have endAt := Compile.placed_right (Compile.placed_right site)
  change Guest.Placed _ (beginAt front c S + (MoveBank.program S (beginAt front c S)).length)
    (tail c S Z _) at endAt
  rw [StreamGate.address] at endAt
  exact endAt

#print axioms paid
#print axioms branch
#print axioms reach
#print axioms placement
end CVPRelease.StreamPrefix
