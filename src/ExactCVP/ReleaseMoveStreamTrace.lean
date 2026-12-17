import ExactCVP.ReleaseMoveStreamRun

/-! # Exact frontier, saved tape and physical events on the path -/

namespace CVPRelease.MoveStream

open LinftySVP.Algorithm (Memory Program State WellFormed run run_add addressBits bits)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length testState testState_pc)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Spec (Basis Coeff)
open MatVec (Mat)
open CVPRelease.Flow (Exit Segment)
open CVP.Parameters (Cost)

variable {pc P Q D b o m n k h u : ℕ} {a t : Memory} {H S : Program} {W : Window}
  {s v w : State} {e : ℤ} {X : Mat m n} {A : Basis m n} {τ : Cost} {ρ : ℝ}
  {ν : PMF (Exit (Coeff n))} {j : Exit (Coeff n)}
variable {μ : PMF (Exit (List (Label m n h)))} {z : Exit (List (Label m n h))}
  {y : Exit (Label m n h)} {xs : List Unit}

/-- Compute the wire length from the fields without constructing the bit list. -/
def wireSize : NetTape.Plan m n → ℕ
  | .padding | .rejected => 0
  | .ask c => 2 * (Moves.bits m + Moves.bits n) + 4 +
      Moves.sumNat fun i => Moves.sumNat fun j => Wire.fractionLength (c.query i j)

theorem wireSize_eq (plan : NetTape.Plan m n) : wireSize plan = MoveOne.wireLength plan := by
  cases plan with
  | padding | rejected => rfl
  | ask c =>
    simp only [wireSize,MoveOne.wireLength,IssuedClip.length,Wire.svpBits_length,
      Moves.sumNat_eq,Moves.bits_eq]

/-- Number of words advanced by a particular plan, including the two
empty headers on either local path. -/
def stride (h : ℕ) (plan : NetTape.Plan m n) :=
  Issued.frontier (MoveOne.p 0 m n h) (wireSize plan)

def used (ls : List (Label m n h)) := ls.foldr (fun l z => stride h l.2.1 + z) 0

theorem used_cons (l : Label m n h) (ls : List (Label m n h)) :
    used (l :: ls) = stride h l.2.1 + used ls := rfl

theorem used_eq (ls : List (Label m n h)) :
    used ls = (ls.map fun l => stride h l.2.1).sum := by
  induction ls with
  | nil => rfl
  | cons l ls ih => rw [used_cons,ih,List.map_cons,List.sum_cons]

theorem cursor_eq (g : MoveOne.Run H S s P b o u h e X A τ ν) (hj : j ∈ ν.support) :
    MoveOne.cursor j.state.mem = P + stride h (MoveOne.request P h A j.state) := by
  obtain ⟨r,header⟩ := g.reusable hj
  rw [MoveOne.cursor,r.bank,Int.toNat_natCast,header,Int.toNat_natCast,stride,
    wireSize_eq,MoveOne.frontier_eq,MoveOne.frontier_eq]
  unfold MoveOne.p MoveOne.r MoveOne.z MoveInit.next MoveInit.q MoveInit.r
  omega

theorem stride_ge (h : ℕ) (plan : NetTape.Plan m n) :
    NetTape.length n h + 2 ≤ stride h plan := by
  rw [stride,MoveOne.frontier_eq]
  unfold MoveOne.p MoveOne.r MoveOne.z MoveInit.next MoveInit.q MoveInit.r
  omega

theorem Ports.unique {o' k' : ℕ} (p : Ports P b o u h k e X a)
    (q : Ports Q b o' u h k' e X a) : Q = P ∧ o' = o ∧ k' = k :=
  ⟨Int.ofNat_inj.mp (q.first.base.symm.trans p.first.base),
   Int.ofNat_inj.mp (q.caller.output.symm.trans p.caller.output),
   Int.ofNat_inj.mp (q.count.symm.trans p.count)⟩

/-- Identify the actual base, destination and count at the head of any
suffix, without storing a mathematical index in a low register. -/
theorem turn_cycle {i : Unit} (turn : Traverse.Turn (body H S τ A X e b h u D pc) i xs s y)
    (p : Ports P b o u h (xs.length+1) e X s.mem) :
    Cycle H S τ A X e b h u D pc P o xs.length s y := by
  obtain ⟨Q,o',k',c⟩ := turn.post
  obtain ⟨rfl,rfl,eq⟩ := p.unique c.2.1
  obtain rfl := Nat.succ.inj eq
  exact c

/-- A visit before reset with its actual local or issued exit and
the observation of that precise return. -/
structure Event (H S : Program) (τ : Cost) (A : Basis m n) (X : Mat m n) (e : ℤ)
    (b h u D pc P o k : ℕ) (s : State) (y : Exit (Label m n h))
    (ν : PMF (Exit (Coeff n))) (j : Exit (Coeff n)) : Prop where
  head : s.pc = pc
  before : Ports P b o u h (k+1) e X s.mem
  draw : MoveOne.Run H S s P b o u h e X A τ ν
  supported : j ∈ ν.support
  observed : y.value = MoveOne.observation P o h A j.state
  classified : MoveOne.Classified S P o h u e X A τ j y.value.2.1
  value : row y.value = j.value
  after : Returned H S A X e P b o h u D pc k j y.state
  ticks : y.ticks = j.ticks + 20

theorem Cycle.event (c : Cycle H S τ A X e b h u D pc P o k s y) :
    ∃ ν j, Event H S τ A X e b h u D pc P o k s y ν j := by
  obtain ⟨pos,p,ν,j,g,hj,r,obs,eq⟩ := c
  refine ⟨ν,j,pos,p,g,hj,obs,?_,?_,r,eq⟩
  · rw [obs]
    exact g.classified hj
  · rw [obs]
    exact funext (g.result hj).row

namespace Event

variable (f : Event H S τ A X e b h u D pc P o k s y ν j)
include f

theorem cursor : MoveOne.cursor j.state.mem = P + stride h y.value.2.1 := by
  rw [f.observed]
  exact cursor_eq f.draw f.supported

theorem limited : stride h y.value.2.1 ≤ MoveOne.increment h A := by
  have le := (f.draw.cursor f.supported).2.1
  rw [f.cursor] at le
  exact Nat.le_of_add_le_add_left le

theorem ports : Ports (P + stride h y.value.2.1) b (o+n) u h k e X y.state.mem :=
  f.cursor ▸ f.after.ports

theorem high (i : ℕ) (hi : 258 ≤ i) (lt : i < P) (ne : i ≠ b-1) (out : i ∉ rg o n) :
    y.state.mem i = s.mem i :=
  (f.after.control.keep _ hi ne).trans ((f.draw.result f.supported).high _ hi lt out)

theorem stored : Edge.RowAt y.state.mem o (row y.value) := by
  rw [f.value]
  exact f.after.row

theorem tape : MoveOne.sample P n h y.state = y.value.1 := by
  rw [f.observed]
  have := f.before.room.sourceEnd
  have := f.before.room.scratch
  funext i
  change decide (y.state.mem (P+i.val) = 2) = decide (j.state.mem (P+i.val) = 2)
  rw [f.after.control.keep _ (by omega) (by omega)]

theorem finish :
    y.value.2.1 = NetTape.prepare A h y.value.1 ∧
    row y.value = Moves.clip A u (y.value.2.1.finish y.value.2.2.1) := by
  rw [f.value,f.observed]
  exact ⟨rfl,f.draw.finish f.supported⟩

/-- The accounting cut after the draw is on the path to this very exit. -/
theorem bill :
    j.state ∈ (run H j.ticks s).support ∧ run H 20 j.state = PMF.pure y.state ∧
    y.state.time - s.time = (j.state.time - s.time) + (y.state.time - j.state.time) ∧
    j.state.time - s.time ≤ MoveOne.cost S τ A X e P h pc o u ∧
    ∃ v w, DenomRAM.Billed H j.state v 13 ∧ DenomRAM.Billed H v w 6 ∧
      y.state.time = w.time + branchCost pc k ∧
      y.state.time - j.state.time = (v.time - j.state.time) + (w.time - v.time) +
        branchCost pc k := by
  have left := f.draw.segment.physical _ f.supported
  have first := (f.draw.result f.supported).time
  rw [f.head] at first
  obtain ⟨v,w,_,r,_,_,_,a,_,_,_,_,jump⟩ := f.after.control
  have := KernelRAM.elapsed left
  have := KernelRAM.elapsed r.member
  have := KernelRAM.elapsed a.member
  have last := jump.time
  exact ⟨left,f.after.control.law,by omega,by omega,v,w,r.bill,a.bill,last,by omega⟩

end Event
end CVPRelease.MoveStream
