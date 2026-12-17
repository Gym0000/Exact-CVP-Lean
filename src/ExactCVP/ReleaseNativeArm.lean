import ExactCVP.ReleaseLargeGate

/-! # Per-input closing of the final branch in the public image -/
namespace CVPRelease.Native
open CVP.Parameters (Cost Schedule Fits HasRate)
open LinftySVP.Algorithm (Program State loadBits init)
open Spec (Basis Coeff cvpBits)
open Greedy (Tapes replay)
open SearchFork (Tasks Input Output)
open LargeGate (Main arms link envelope Realizes)
open FlagImage (Stage Local)
open CVPRelease.Flow (Exit)

def body (big : Main) := ColumnGate.prepend (FlagImage.body (GreedyGate.parts (arms big)))
def writePC (big : Main) (c : Schedule) (S Z : Program) := 192 + (body big c S Z).length
def pushPC (big : Main) (c : Schedule) (S Z : Program) :=
  SearchFork.finish (arms big) c S Z (GreedyGate.next S)

def cost (big : Main) (c : Schedule) (S Z : Program) (hi F : Cost) : Cost :=
  fun n L => SearchFork.cost (arms big) c S Z (GreedyGate.next S)
    (LargeGate.fee c S n L) (hi n L) (envelope c F n L) +
    ReturnGate.clock (envelope c F) (pushPC big c S Z) n L

variable {big : Main} {c : Schedule} {S Z : Program} {U hi F : Cost} {T : ℕ → ℕ}
    {m n : ℕ} {A : Basis m n} {t : Fin m → ℚ} {s : State} {x : Tapes n} {ρ : ℝ}

theorem shared (big : Main) (c : Schedule) (S Z : Program) :
    LargeGate.link big c S Z = Ports.image c (body big c S Z) := rfl

theorem end_eq (big : Main) (c : Schedule) (S Z : Program) :
    writePC big c S Z = pushPC big c S Z + (Transport.program (pushPC big c S Z)).length := by
  have a := SearchFork.endPC (GreedyGate.pieces (arms big)).fork c S Z
  rw [SearchFork.atPush,LargeGate.atFork] at a
  exact a

theorem locations (big : Main) (c : Schedule) (S Z : Program) :
    SearchFork.Sites (arms big) (link big c S Z) c S Z (GreedyGate.next S) ∧
    Guest.Placed (link big c S Z) (pushPC big c S Z) (Transport.program (pushPC big c S Z)) := by
  let p := GreedyGate.parts (arms big)
  have rest := (Ports.suffix c (body big c S Z)).1.right
  rw [ColumnRAM.code_length] at rest
  have tail := (FlagImage.split (p:=p) (H:=link big c S Z) (c:=c) (S:=S) (Z:=Z) rest).2
  unfold p at tail
  rw [GreedyGate.exit] at tail
  have pl : Guest.Placed (link big c S Z) (GreedyGate.next S)
      (SearchFork.code (arms big) c S Z (GreedyGate.next S) ++
        Transport.program (pushPC big c S Z)) := tail
  have right := Compile.placed_right pl
  rw [SearchFork.code_end] at right
  exact ⟨SearchFork.sites (Compile.placed_left pl),right⟩

theorem prefixRun (big : Main) (Z : Program) (full : LinearIndependent ℚ A.col)
    (t : Fin m → ℚ) (hc : 100000 ≤ c.q) (hs : Spec.ExactSVP S ρ) :
    let L := (cvpBits A t).length
    ∃ μ, Stage (link big c S Z) (init (loadBits (cvpBits A t)))
      (GreedyMachine.fee c S (Rect.cost hs) n L)
      (Greedy.history A (Driver.rounds n) S (Rect.cost hs) n)
      (GreedyMachine.Handed c S A t) μ := by
  intro L
  obtain ⟨rest,eq⟩ := GreedyMachine.shared (arms big) c S Z
  rw [LargeGate.link,eq,GreedyMachine.common,List.append_assoc]
  exact GreedyMachine.prefix_run full t (fun _ => hc) hs rest

theorem per_input (full : LinearIndependent ℚ A.col)
    (history : x ∈ (Greedy.history A (Driver.rounds n) S U n).support)
    (h : Regime.main c n = true → Realizes big c S Z U T hi F) :
    let L := (cvpBits A t).length
    Tasks (arms big) (link big c S Z) S Z U T c (Update.plan c S) (GreedyGate.next S)
      A t x (LargeGate.fee c S n L) (hi n L) (envelope c F n L) := by
  intro L
  by_cases good : Regime.main c n = true
  · have work := LargeGate.build (h good) m n A t full x history
    dsimp only at work
    rw [LargeGate.atFork] at work
    exact work
  · constructor
    · intro guard z ready pc here
      change ∃ y, Local _ _ y _ ∧ y.pc = GreedyGate.next S+1+
        (SmallArm.program (GreedyGate.next S+1)).length ∧ _
      rw [SmallArm.length]
      exact LargeGate.small S F full guard ready pc here
    · exact fun hg => False.elim (good hg)

def delivered (pc L F : ℕ) (v : Coeff n) (s : State) :=
  ExitFields.Row L F ⟨v,s,0⟩ ∧ s.pc = pc

theorem continuation (full : LinearIndependent ℚ A.col)
    (hx : x ∈ (Greedy.history A (Driver.rounds n) S U n).support)
    (ready : GreedyMachine.Handed c S A t x s)
    (h : Regime.main c n = true → Realizes big c S Z U T hi F) :
    let L := (cvpBits A t).length
    ∃ μ, Stage (link big c S Z) s (cost big c S Z hi F n L)
      (Services.after RecPlan.fair (Services.oneSVP S U) (Services.oneZWT Z T) c t (replay A x n))
      (delivered (writePC big c S Z) L (ReturnGate.fields (envelope c F) n L)) μ := by
  intro L
  let change := (replay A x n).change
  obtain ⟨fork,write⟩ := locations big c S Z
  obtain ⟨μ,step⟩ := SearchFork.join (per_input (t:=t) full hx h) fork
    ⟨ready.2.1,ready.2.2.1,ready.2.2.2.2⟩ ready.1
  let pay := ReturnGate.clock (envelope c F) (pushPC big c S Z)
  let post := delivered (n:=n) (writePC big c S Z) L (ReturnGate.fields (envelope c F) n L)
  have run (z) (hz : z ∈ μ.support) (row : SearchFork.reached (pushPC big c S Z) L
      (envelope c F n L) change z.value z.state) :
      ∃ u, Local (link big c S Z) z.state u (pay n L) ∧ post (Tiny.push change z.value) u := by
    have mem : z.value ∈ (Reduced.law (replay A x n).basis t c S Z U T).support := by
      rw [← step.law]
      exact (PMF.mem_support_map_iff ..).mpr ⟨_,hz,rfl⟩
    have bounds := Reduced.all full hx mem
    obtain ⟨u,act,pc,ans⟩ := ReturnGate.returned _ _ _ change z.value z.state
      (InputBounds.input full t).cols row.2 row.1 write bounds.1 bounds.2
    exact ⟨u,act,ans,pc.trans (end_eq ..).symm⟩
  rw [Reduced.transport]
  exact step.next (Tiny.push change) run

#print axioms body
#print axioms locations
#print axioms prefixRun
#print axioms continuation
end CVPRelease.Native
