import ExactCVP.ReleaseGroupKernel
import ExactCVP.ReleaseDenseFeed
import ExactCVP.ReleaseOrderFrame
import ExactCVP.ReleaseJoinEnvelope

/-! # One orientation, including its original dense request and true target -/
namespace CVPRelease.OrderSide
open LinftySVP.Algorithm (Program State Memory)
open FlagImage (Stage)
open Spec (Basis Coeff)
open DenseFeed (Side Source Input)
open GroupKernel (funds growth)
open Edge (FitsTable)
open ScoreRAM (clearedX clearedV)
open OrderFrame (Pass Completed AtReturn Separate)
open CVP.Parameters (Fits)

variable {m n : ℕ}

structure SignedData (d : Source m n) (w : ℕ) : Prop where
  rows : FitsTable w d.xs.get
  other : FitsTable w d.ys.get
  shift : Edge.Fits w (ActualTags.bitLift d.w)
  matrix : FitsTable w (clearedX d.B d.t)
  target : Edge.Fits w (clearedV d.B d.t)

def program (o : Side) (pc : ℕ) (Z : Program) :=
  DenseFeed.image o ++ GroupKernel.program (pc+66) Z

theorem length (o : Side) (pc : ℕ) (Z : Program) :
    (program o pc Z).length = 3301 + 16*Z.length := by
  rw [program,List.length_append,DenseFeed.image_length,GroupKernel.length];omega

def next (pc : ℕ) (Z : Program) := pc+(3301+16*Z.length)

def endAt (d : Source m n) (o : Side) (w : ℕ) :=
  (d.gate o).p + growth (d.gate o) w

def measure (D : GroupGate.Data m n) (L w : ℕ) :=
  m + n + D.p.size + D.u.size + D.v.size + L.size + w

def joinCost (D : GroupGate.Data m n) (L w : ℕ) :=
  (D.Q+D.u+D.v+1) * JoinEnvelope.unitCost (measure D L w)

def sideCost (D : GroupGate.Data m n) (Z : Program) (L K w pc : ℕ) :=
  joinCost D L w + joinCost D L w + GroupEntry.overhead D pc (GroupKernel.finish pc Z) +
    GroupEngine.reserve D (funds D Z K w pc)

def price (d : Source m n) (o : Side) (Z : Program) (L K w pc : ℕ) :=
  DenseFeed.setupPrice d + sideCost (d.gate o) Z L K w (pc+66)

noncomputable def law (d : Source m n) (o : Side) (Z : Program) (T : ℕ → ℕ) :=
  let D := d.gate o
  DenseCoeff.law D.c d.B d.t (d.t₁ o) (d.t₂ o) D.shift D.xs D.ys Z T

variable {d : Source m n} {w K : ℕ} {o : Side} {P Z : Program} {s q y : State} {T : ℕ → ℕ}
    {ρ δ : ℝ} {D : GroupGate.Data m n}

theorem SignedData.incoming (b : SignedData d w) (o : Side) :
    JoinEnvelope.Incoming (d.gate o) w := by
  have zero : Edge.Fits w (fun i : Fin m =>
      CVPBase.Distance.clear (Twice.inputDen d.B d.t) ((0 : Fin m → ℚ) i)) := by
    intro i
    simp [CVPBase.Distance.clear]
  have mat : FitsTable w (fun i j => CVPBase.Distance.clear (Twice.inputDen d.B d.t) (d.B i j)) :=
    by rw [Twice.inputDen_eq];exact b.matrix
  have tgt : Edge.Fits w (fun i => CVPBase.Distance.clear (Twice.inputDen d.B d.t) (d.t i)) :=
    by rw [Twice.inputDen_eq];exact b.target
  cases o
  · exact ⟨⟨b.rows,b.shift,mat,tgt⟩,b.other,zero⟩
  · exact ⟨⟨b.other,b.shift,mat,zero⟩,b.rows,tgt⟩

theorem source (input : Input d s.mem) (b : SignedData d w)
    (p : DenseFeed.SetupRun d o P s q) (Z : Program) (K : ℕ) :
    GroupVisit.Source (d.gate o) d.B d.t (d.t₁ o) (d.t₂ o) q
      (funds (d.gate o) Z K w q.pc) d.target w := by
  have l := input.layout
  refine ⟨p.ready.input,p.ready.fresh,?_,l.matrix.high,l.target.high,
    l.target.bound.trans (Nat.le_add_right ..),p.ready.target,p.ready.arrays.target,
    rfl,(d.lengths _ input.dense).2,b.incoming o,?_,?_,le_rfl⟩
  · cases o
    · exact ⟨l.xs.high,l.ys.high,l.shift.high⟩
    · exact ⟨l.ys.high,l.xs.high,l.shift.high⟩
  · exact fun i j => (b.matrix i j).trans (Nat.le_add_right w 2)
  · exact fun i => (b.target i).trans (Nat.le_add_right w 2)

theorem limit (P Z : Program) (K : ℕ) (r : GroupGate.Input D q.mem)
    (h : JoinEnvelope.Incoming D w) :
    GroupKernel.price D P Z q K w ≤ sideCost D Z P.length K w q.pc := by
  have e : JoinEnvelope.Sizes D P.length (measure D P.length w) := by
    constructor
    all_goals try apply JoinEnvelope.incoming_mono h
    all_goals unfold measure;omega
  obtain ⟨paid,run,_⟩ := JoinEnvelope.bounds r e
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add run paid) _) _

structure Answer (d : Source m n) (o : Side) (w : ℕ) (Z : Program) (s : State)
    (x : Option (Coeff n)) (y : State) : Prop where
  pc : y.pc = next s.pc Z
  live : y.halted = false
  done : ∃ f ≤ endAt d o w, Completed d.F f (w+2) s.mem y.mem x
  owns : y.mem 183 = 1 → d.F ≤ (y.mem 184).toNat

theorem execute (fit : Fits d.c ρ δ) (calls : Signed.Calls Z T)
    (rate : ∀ N : ℕ, 2 ≤ N → (T N : ℝ) ≤ K * (N : ℝ) ^ (3 - δ))
    (input : Input d s.mem) (b : SignedData d w) (live : s.halted = false)
    (site : Guest.Placed P s.pc (program o s.pc Z)) :
    ∃ μ, Stage P s (price d o Z P.length K w s.pc) (law d o Z T) (Answer d o w Z s) μ := by
  unfold program at site
  obtain ⟨q,p⟩ := DenseFeed.setup_placed input live (Compile.placed_left site)
  have main := Compile.placed_right site
  rw [DenseFeed.image_length,← p.path.next] at main
  have ready := source input b p Z K
  obtain ⟨ν,stage,_⟩ := GroupKernel.execute (D:=d.gate o) fit calls rate ready
    p.path.live p.well main
  have paid := SearchFork.weaken stage (limit P Z K p.ready.input (b.incoming o))
  have total : Stage P q (sideCost (d.gate o) Z P.length K w q.pc)
      (law d o Z T) (Answer d o w Z s) ν := by
    refine ⟨paid.segment,paid.law,?_⟩
    intro y hy
    obtain ⟨⟨out,link,owns⟩,charge⟩ := paid.post y hy
    obtain ⟨f,ptr,lo,hi,clean,row⟩ := out.row
    have le : d.F ≤ (d.gate o).p := Nat.le_add_right ..
    refine ⟨⟨?_,out.live,⟨f,hi,link.trans (p.path.frame _ (DenseFeed.high_safe o (by decide))),
      ?_,ptr,le.trans lo,clean,row⟩,fun flag => le.trans (owns flag)⟩,charge⟩
    · rw [out.dest,GroupKernel.finish,p.path.next,next];omega
    · exact fun i high lt => (out.prior _ high (lt.trans_le le)).trans (p.ready.high _ high)
  rw [p.path.next] at total
  exact total.before p.localRun

#print axioms program
#print axioms SignedData.incoming
#print axioms limit
#print axioms execute
end CVPRelease.OrderSide
