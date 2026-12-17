import ExactCVP.ReleaseMoveStreamLayout

/-! # Reset, stride, decrement and signed back edge on one supported exit -/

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

/-- Uniform address limit for the control blocks. The count fits even at rank zero. -/
def cap (P k h : ℕ) (A : Basis m n) := max (P + k*MoveOne.increment h A) k
def window (D : ℕ) := DenomRAM.window D 0

def branchCost (pc k : ℕ) := 1 + addressBits 22 + addressBits pc + addressBits k
def controlCost (D pc : ℕ) (S : Program) :=
  QueryRAM.charge D (testPC pc S) 0 6 + branchCost pc D

def tailCost (S : Program) (A : Basis m n) (e : ℤ) (P h u D pc : ℕ) :=
  MoveOne.resetCost P h u e A (resetPC pc S) + controlCost D pc S

theorem tail_ge (S : Program) (A : Basis m n) (e : ℤ) (P h u D pc : ℕ) :
    20 ≤ tailCost S A e P h u D pc := by
  have hr : 13 ≤ MoveOne.resetCost P h u e A (resetPC pc S) := Issued.charge_ge ..
  have ha : 6 ≤ QueryRAM.charge D (testPC pc S) 0 6 := Issued.charge_ge ..
  unfold tailCost controlCost branchCost
  omega

/-- A live loop head when the count is positive, otherwise the caller continuation. -/
def nextPC (pc : ℕ) (S : Program) (k : ℕ) := if 0 < k then pc else endPC pc S

/-- Both placed blocks carry their actual instruction bills and physical write prefixes.
The final transfer charges the signed test of the decremented word. -/
def Control (H S : Program) (A : Basis m n) (e : ℤ) (P b h u D pc k : ℕ)
    (s z : State) : Prop :=
  ∃ v w, s.pc = resetPC pc S ∧
    QueryRAM.Returned (MoveOne.resetWindow P h u e A) H s v
      MoveOne.resetText 13 13 MoveOne.resetWrites ∧
    v.pc = advancePC pc S ∧ v.mem 101 = (b : ℤ) ∧ v.mem (b-1) = ((k+1 : ℕ) : ℤ) ∧
    QueryRAM.Returned (window D) H v w advanceText 6 6 (advanceWrites b) ∧
    w.pc = testPC pc S ∧ w.mem 22 = (k : ℤ) ∧
    H[w.pc]? = some (.jmpPos 22 pc) ∧ z = testState 22 pc w ∧
    Clear.Path H w z 1 (branchCost pc k) ∅

variable {z : State}

theorem Control.law (c : Control H S A e P b h u D pc k s z) : run H 20 s = PMF.pure z := by
  obtain ⟨v,w,_,r,_,_,_,a,_,_,_,_,j⟩ := c
  rw [show 20 = 13+(6+1) by decide,run_add,r.law,PMF.pure_bind,run_add,a.law,PMF.pure_bind,
    j.run_eq]

theorem Control.time (c : Control H S A e P b h u D pc k s z) (bd : k ≤ D) :
    z.time ≤ s.time + tailCost S A e P h u D pc := by
  obtain ⟨v,w,_,r,vpc,_,_,a,wpc,_,_,_,j⟩ := c
  have tr := r.time
  have ta := a.time
  rw [vpc] at tr
  rw [wpc] at ta
  change v.time ≤ s.time + MoveOne.resetCost P h u e A (resetPC pc S) at tr
  change w.time ≤ v.time + QueryRAM.charge D (testPC pc S) 0 6 at ta
  have tj : branchCost pc k ≤ branchCost pc D := Nat.add_le_add_left (Nat.size_le_size bd) _
  rw [j.time,tailCost,controlCost]
  omega

theorem Control.keep (c : Control H S A e P b h u D pc k s z) (i : ℕ) (hi : 258 ≤ i)
    (ne : i ≠ b-1) : z.mem i = s.mem i := by
  obtain ⟨v,w,_,r,_,_,_,a,_,_,_,rfl,_⟩ := c
  have old := advance_keep a.frame i (by omega) (by omega) ne
  exact old.trans (r.frame i (by
    simp only [MoveOne.resetWrites,Finset.mem_insert,Finset.mem_singleton]
    omega))

structure Returned (H S : Program) (A : Basis m n) (X : Mat m n) (e : ℤ)
    (P b o h u D pc k : ℕ) (j : Exit (Coeff n)) (z : State) : Prop where
  control : Control H S A e P b h u D pc k j.state z
  pc_eq : z.pc = nextPC pc S k
  live : z.halted = false
  well : WellFormed z
  ports : Ports (MoveOne.cursor j.state.mem) b (o+n) u h k e X z.mem
  row : Edge.RowAt z.mem o j.value

theorem resume (site : Sites H S pc) (atHead : s.pc = pc)
    (p : Ports P b o u h (k+1) e X s.mem)
    (hi : P ≤ D) (bd : k+1 ≤ D)
    (g : MoveOne.Run H S s P b o u h e X A τ ν) (hj : j ∈ ν.support) :
    ∃ z, Returned H S A X e P b o h u D pc k j z := by
  have out := g.result hj
  have jp : j.state.pc = resetPC pc S := by rw [out.pc,atHead,resetPC]
  obtain ⟨v,r,vpc,wf,entry,_,keep,lt,_⟩ := g.reset hj (by rw [jp]; exact site.reset)
  rw [jp] at vpc
  change v.pc = advancePC pc S at vpc
  have d := p.room
  have := d.sourceEnd
  have := d.scratch
  have cnt : v.mem (b-1) = ((k+1 : ℕ) : ℤ) :=
    (keep _ d.scratch).trans ((out.high _ d.scratch (by omega) d.head.2).trans p.count)
  obtain ⟨w,a,wpc,ports,test⟩ := advance (W := window D) d lt.le entry cnt hi bd r.live
    (by rw [vpc]; exact site.advance)
  rw [vpc] at wpc
  change w.pc = testPC pc S at wpc
  have fetch : H[w.pc]? = some (.jmpPos 22 pc) := by rw [wpc]; exact site.test
  have jump : Clear.Path H w (testState 22 pc w) 1 (branchCost pc k) ∅ :=
    Clear.Path.jump a.live fetch test
  have ctl : Control H S A e P b h u D pc k j.state (testState 22 pc w) :=
    ⟨v,w,jp,r,vpc,entry.caller.source,cnt,a,wpc,test,fetch,rfl,jump⟩
  refine ⟨_,ctl,?_,jump.live,Verdict.run_wellFormed H 1 (a.well wf)
    (by rw [jump.run_eq,PMF.mem_support_pure_iff]),ports,?_⟩
  · simp [testState_pc,test,wpc,nextPC,endPC]
  · intro i
    have := d.high
    have apart := d.head.2
    rw [mem_rg] at apart
    exact (ctl.keep _ (by omega) (by omega)).trans (out.row i)

end CVPRelease.MoveStream
