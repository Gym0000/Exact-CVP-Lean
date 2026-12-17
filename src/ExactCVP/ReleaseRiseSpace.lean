import ExactCVP.ReleaseRiseLoop

/-! # Additive space control through every invocation of the backward loop

The scalar time allowance may itself be exponential. Keep an independent
increment for allocation so that a later call only sees the binary length
of an address bounded by the initial cursor plus a sum of increments.
-/
namespace CVPRelease.RiseSpace
open LinftySVP.Algorithm (Program State Memory)
open LinftySVP.Algorithm.Structured (At)
open SpineLaw (Table terminal)
open FlagImage (Stage)
open RiseLoop
open CVPRelease.Flow (Exit)

variable {m n j k unit grow i : ℕ} {P body : Program} {x : Input m n} {entry s u z : State}
  {xs : Table} {hj : j+1 < x.frames.length}

def Space (x : Input m n) (grow i : ℕ) (s : State) :=
  265 ≤ base s.mem ∧ free s.mem ≤ x.firstFree + i*grow

def Single (x : Input m n) (P body : Program) (entry : State) (unit grow : ℕ) : Prop :=
  ∀ j (hj : j+1 < x.frames.length) xs u,
    Request x P entry unit j hj xs u → 265 ≤ base u.mem →
    free u.mem ≤ x.firstFree + n*grow →
    At P (slot entry.pc) (installed body entry.pc) →
    ∃ μ, Stage P u unit (x.emit j hj xs)
      (fun ys v => Returned body entry.pc u ys v ∧ 265 ≤ base v.mem ∧
        free v.mem ≤ free u.mem + grow) μ

theorem scan_space {hj : j < x.frames.length} (a : Scan x P entry.pc j hj s u)
    (h : Space x grow i s) : Space x grow i u := by
  unfold Space base free
  rw [SpineRise.preserved a.frame 167 (by decide),SpineRise.preserved a.frame 164 (by decide)]
  exact h

theorem more (h : Start x entry) (place : Sites P body entry.pc)
    (single : Single x P body entry unit grow)
    (prev : Trail x P body entry unit (j+1) hj xs s k)
    (bound : Space x grow i s) (count : i ≤ n) :
    ∃ μ, Paid P s (turnCost x unit entry.pc) (x.emit j hj xs)
      (fun ys z t => Trail x P body entry unit j (Nat.lt_of_succ_lt hj) ys z (k+t) ∧
        Space x grow (i+1) z) μ := by
  have ready := prev.head h
  obtain ⟨u,a⟩ := scan h place ready
  have req := request h ready prev.physical a
  have lim := scan_space a bound
  obtain ⟨μ,st⟩ := single j hj xs u req lim.1
    (lim.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ count) _)) place.call
  have run : Stage P u unit (x.emit j hj xs) (Returned body entry.pc u) μ :=
    ⟨st.segment,st.law,fun e he => ⟨(st.post e he).1.1,(st.post e he).2⟩⟩
  have step : Paid P u unit (x.emit j hj xs)
      (fun ys v _ => Returned body entry.pc u ys v ∧ Space x grow (i+1) v) μ := by
    apply Paid.ofStage st
    intro e _ out
    refine ⟨out.1,out.2.1,out.2.2.trans ?_⟩
    rw [Nat.succ_mul,← Nat.add_assoc]
    exact Nat.add_le_add_right lim.2 _
  refine Exists.elim (step.after (c:=SmallDispatch.branchFee (header entry.pc)
    (cursorBits x unit)) (post:=fun ys z t =>
      Trail x P body entry unit j (Nat.lt_of_succ_lt hj) ys z
        (k+(scanTicks x (j+1)+t)) ∧ Space x grow (i+1) z) ?_)
      (fun _ next => Paid.before a.go a.live a.paid next)
  intro e he out
  have bank := out.1.bank req.bank (run.segment.physical e he) (run.post e he).2
  have code : P[e.state.pc]? = some (.jmpPos 164 (header entry.pc)) := by
    rw [out.1.location];exact place.again
  obtain ⟨z,bj,pc⟩ := jump_free bank out.1.live code
  have r : Turn x P body entry unit j hj xs s u e z := ⟨a,req,⟨μ,run,he⟩,bj,pc⟩
  exact ⟨z,1,bj.go,bj.live,bj.paid,Trail.step prev r,by unfold Space;rw [bj.same];exact out.2⟩

theorem headers (h : Start x entry) (high : 265 ≤ x.firstFree) (place : Sites P body entry.pc)
    (single : Single x P body entry unit grow) (i : ℕ) (hj : j < x.frames.length)
    (index : j+1+i = x.frames.length) :
    ∃ μ, Paid P entry (partialCost x unit entry.pc i) (x.dist j)
      (fun xs s k => Trail x P body entry unit j hj xs s k ∧ Space x grow i s) μ := by
  induction i generalizing j with
  | zero =>
    obtain ⟨s,b⟩ := booted h place
    rw [x.dist_last index,partialCost,Nat.zero_mul,Nat.add_zero]
    have initial : Space x grow 0 s := by
      simp only [Space,base,free,b.addr,b.cursor,Int.toNat_natCast,Nat.zero_mul,Nat.add_zero]
      exact ⟨high,le_rfl⟩
    exact Paid.point b.path.run_eq b.path.live b.path.paid terminal ⟨Trail.first index b,initial⟩
  | succ i ih =>
    have hj' : j+1 < x.frames.length := by omega
    obtain ⟨_,p⟩ := ih hj' (by omega)
    rw [x.dist_step hj',partialCost,Nat.succ_mul,← Nat.add_assoc]
    exact p.follow _ (fun _ _ prev => more h place single prev.1 prev.2 (by have := x.length;omega))

theorem execute (h : Start x entry) (high : 265 ≤ x.firstFree)
    (site : At P entry.pc (program body entry.pc)) (single : Single x P body entry unit grow) :
    ∃ μ, Complete x P body entry unit μ ∧ ∀ e ∈ μ.support,
      Space x grow (x.frames.length-1) e.state := by
  have place := sites site
  obtain ⟨_,p⟩ := headers h high place single (x.frames.length-1) x.length.1
    (by have := x.length;omega)
  obtain ⟨μ,pay⟩ := p.after (c:=finishCost x body unit entry.pc)
    (post:=fun xs z k => Traversal x P body entry unit xs z k ∧ Space x grow (x.frames.length-1) z)
    (by
      intro e _ prev
      obtain ⟨z,g⟩ := finish h place (prev.1.head h)
      have span := g.run
      refine ⟨z,33,span.1,span.2.1,span.2.2,⟨_,_,prev.1,g,rfl⟩,?_⟩
      obtain ⟨t,a,b⟩ := g.path
      unfold Space
      rw [b.same]
      exact scan_space a prev.2)
  exact ⟨μ,⟨h,site,pay.segment,pay.law,fun e he =>
    ⟨(pay.post e he).1.1,(pay.post e he).2⟩⟩,fun e he => (pay.post e he).1.2⟩

#print axioms scan_space
#print axioms more
#print axioms headers
#print axioms execute
end CVPRelease.RiseSpace
