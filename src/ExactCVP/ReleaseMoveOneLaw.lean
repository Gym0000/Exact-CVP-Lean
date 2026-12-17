import ExactCVP.ReleaseMoveOneFrame

/-! # Exact joint law read from the final memory of the complete draw -/

namespace CVPRelease.MoveOne

open LinftySVP.Algorithm (Program State)
open Spec (Basis Coeff svpBits)
open MatVec (Mat)
open NetTape (Plan)
open CVPRelease.Flow (Exit)
open CVP.Parameters (Cost)
open IssuedClip.Flow (map_on)

variable {P b o m n h u : ℕ} {e : ℤ} {X : Mat m n} {A : Basis m n}
  {H S : Program} {s v : State} {plan : Plan m n}
  {ν : PMF (Exit (Coeff n))} {τ : Cost} {j : Exit (Coeff n)}

/-- Optional physical parser result. On both no-call paths the parser flag
is cleared. The plan retains the distinction between those paths. -/
noncomputable def replies (S : Program) (τ : Cost) : Plan m n → PMF (Option (Coeff n))
  | .padding | .rejected => PMF.pure none
  | .ask c => Decode.kernel S (svpBits c.query) (τ n (IssuedClip.length c)) n

theorem Dispatch.parser (d : Dispatch H S v P b o u h e X A τ plan ν) :
    ν.map (fun t => (Issued.read n t.state.mem,IssuedClip.output n t.state.mem)) =
      (replies S τ plan).map (fun a => (a,Moves.clip A u (plan.finish a))) := by
  have branch := d.branch
  cases plan with
  | padding | rejected =>
    rw [replies,PMF.pure_map]
    have aux := fun t ht => Local.result branch (j := t) ht
    refine Eq.trans (map_on (g := Function.const _ (none,(0 : Coeff n))) ?_) ?_
    · intro t ht
      have value := (d.delivered.valid t ht).2.2.2.2.2.1
      exact Prod.ext (aux t ht).2.2.2 (value.symm.trans (aux t ht).2.2.1)
    · rw [PMF.map_const, (NetTape.finish_failure _).1,IssuedClip.clip_zero]
  | ask c =>
    obtain ⟨_,_,_,_,_,_,g,rfl⟩ := (show Called .. from branch)
    rw [PMF.map_comp]
    exact g.jointLaw

theorem Dispatch.answer (d : Dispatch H S v P b o u h e X A τ plan ν) :
    ν.map (fun t => Edge.rowView t.state.mem o n) =
      (NetTape.answer (NetCall.service S τ) plan).map (Moves.clip A u) := by
  refine Eq.trans (map_on ?_) d.delivered.law
  intro t ht
  obtain ⟨_,_,_,_,_,value,row,_⟩ := d.delivered.valid t ht
  exact (funext row).trans value

/-- All four coordinates are read from the same returning state. -/
def observation (P o h : ℕ) (A : Basis m n) (t : State) :=
  (sample P n h t, request P h A t, Issued.read n t.mem, Edge.rowView t.mem o n)

namespace Run

variable (g : Run H S s P b o u h e X A τ ν)
include g

/-- Integrate a physical observation against the true tape marginal. -/
theorem consume {β : Type} (f : State → β) (L : NetTape.Tape n h → PMF β)
    (law : ∀ {y v ξ}, Bridge H S s P b o u e X A y v →
      Dispatch H S v P b o u h e X A τ (NetTape.prepare A h y.value) ξ →
      ξ.map (fun j => f j.state) = L y.value) :
    ν.map (fun j => f j.state) = (Draw.fairBits (NetTape.length n h)).bind L := by
  obtain ⟨μ,κ,chain,rfl⟩ := g.coupled
  rw [← chain.draw.fair,PMF.bind_map,joined,Flow.sequence,PMF.map_bind]
  apply Flow.bind_on
  intro y hy
  obtain ⟨v,a,d⟩ := chain.next y hy
  rw [PMF.map_comp,PMF.map_comp]
  exact law a d

theorem fair :
    ν.map (fun j => sample P n h j.state) = Draw.fairBits (NetTape.length n h) := by
  have aux := g.consume (sample P n h) PMF.pure (by
    intro y v ξ a d
    refine Eq.trans (map_on (g := Function.const _ y.value) (fun _ ht => a.observe d ht)) ?_
    rw [PMF.map_const])
  rwa [PMF.bind_pure] at aux

theorem plans :
    ν.map (fun j => request P h A j.state) =
      (Draw.fairBits (NetTape.length n h)).map (NetTape.prepare A h) := by
  rw [← g.fair,PMF.map_comp]
  rfl

/-- The fair tape, exact plan including multiplier and matrix, optional guest
reply, and all n output words. Malformed outcomes remain in the kernel. -/
theorem joint :
    ν.map (fun j => observation P o h A j.state) =
      (Draw.fairBits (NetTape.length n h)).bind fun x =>
        let a := NetTape.prepare A h x
        (replies S τ a).map fun w => (x,a,w,Moves.clip A u (a.finish w)) := by
  apply g.consume (observation P o h A)
  intro y v ξ f d
  let a := NetTape.prepare A h y.value
  have eq := congrArg (PMF.map (fun pair => (y.value,a,pair))) d.parser
  rw [PMF.map_comp,PMF.map_comp] at eq
  refine Eq.trans (map_on ?_) eq
  intro j hj
  have obs : sample P n h j.state = y.value := f.observe d hj
  obtain ⟨_,_,_,_,_,value,row,_⟩ := d.delivered.valid j hj
  have read : Edge.rowView j.state.mem o n = IssuedClip.output n j.state.mem :=
    (funext row).trans value
  rw [observation,request,obs,read]
  rfl

/-- The joint law also has a formulation solely in terms of the public
coefficient service and NetTape.answer. -/
theorem answer :
    ν.map (fun j => (request P h A j.state,Edge.rowView j.state.mem o n)) =
      ((Draw.fairBits (NetTape.length n h)).map (NetTape.prepare A h)).bind fun a =>
        (NetTape.answer (NetCall.service S τ) a).map (fun c => (a,Moves.clip A u c)) := by
  rw [PMF.bind_map]
  apply g.consume (fun t => (request P h A t,Edge.rowView t.mem o n))
  intro y v ξ f d
  have eq := congrArg (PMF.map (fun c => (NetTape.prepare A h y.value,c))) d.answer
  rw [PMF.map_comp,PMF.map_comp] at eq
  refine Eq.trans (map_on ?_) eq
  intro j hj
  have obs : sample P n h j.state = y.value := f.observe d hj
  rw [request,obs]
  rfl

theorem bufferLaw :
    ν.map (fun j => Edge.rowView j.state.mem o n) =
      (NetTape.draw A (NetCall.service S τ) h).map (Moves.clip A u) := by
  rw [NetTape.draw,← Draw.fairBits_uniform,PMF.map_bind,PMF.bind_map]
  apply g.consume (fun t => Edge.rowView t.mem o n)
  exact fun _ d => d.answer

theorem valueLaw :
    ν.map Exit.value = (NetTape.draw A (NetCall.service S τ) h).map (Moves.clip A u) := by
  refine Eq.trans (map_on ?_) g.bufferLaw
  exact fun j hj => (funext (g.result hj).row).symm

theorem outputLaw :
    ν.map (fun j => IssuedClip.output n j.state.mem) =
      (NetTape.draw A (NetCall.service S τ) h).map (Moves.clip A u) := by
  refine Eq.trans (map_on ?_) g.valueLaw
  exact fun j hj => (g.result hj).output.symm

/-- Interpret the actual plan marginal with the syntactic service. -/
theorem weak (G : Program) (T : Cost) :
    (ν.map (fun j => request P h A j.state)).bind (NetTape.answer (Rect.replies G T)) =
      Weak.draw A G T h := by
  rw [g.plans,PMF.bind_map]
  exact NetTape.fairBits_bind_eq A G T h

end Run

#print axioms Run.joint
#print axioms Run.answer
#print axioms Run.bufferLaw

end CVPRelease.MoveOne
