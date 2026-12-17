import ExactCVP.ReleaseRisePriceRequest

/-! # Locating the priced requests on a particular supported return -/

namespace CVPRelease.RisePrice

open RiseLoop
open LinftySVP.Algorithm (Program State run run_add)
open LinftySVP.Algorithm.Structured (SameOutside)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open SpineLaw (Table)
open CVPRelease.Flow (Exit)

variable {m n i j k t unit d b g : ℕ} {x : Input m n} {P body : Program}
  {entry s u z : State} {xs : Table} {e : Exit Table}
  {hj : j < x.frames.length} {hi : i+1 < x.frames.length}

theorem scan_free (a : Scan x P entry.pc j hj s u) : free u.mem = free s.mem := by
  unfold free
  rw [SpineRise.preserved a.frame 164 (by decide)]

theorem turn_free (a : Turn x P body entry unit i hi xs s u e z) :
    free s.mem = free u.mem ∧ free u.mem ≤ free z.mem := by
  rw [a.again.same]
  exact ⟨(scan_free a.scan).symm,a.returned.advance⟩

theorem finish_free (a : Finish x P body entry unit s z) :
    free z.mem = free s.mem := by
  obtain ⟨v,read,jump⟩ := a.path
  rw [jump.same]
  exact scan_free read

/-- A call as in RiseLoop.Occurs, with the additional link between the
incoming cursor of the call and the cursor of this very continuation. -/
def Call (x : Input m n) (P body : Program) (entry : State) (unit i : ℕ)
    (hi : i+1 < x.frames.length) (z : State) (ticks : ℕ) : Prop :=
  ∃ k xs s u e w t,
    Trail x P body entry unit (i+1) hi xs s k ∧
    Turn x P body entry unit i hi xs s u e w ∧
    ticks = k + (scanTicks x (i+1) + (e.ticks+1)) + t ∧
    z ∈ (run P t w).support ∧ free u.mem ≤ free z.mem

theorem Call.extend (a : Call x P body entry unit i hi s k)
    (path : z ∈ (run P t s).support) (le : free s.mem ≤ free z.mem) :
    Call x P body entry unit i hi z (k+t) := by
  obtain ⟨a,xs,v,u,e,w,r,prev,turn,eq,tail,limit⟩ := a
  refine ⟨a,xs,v,u,e,w,r+t,prev,turn,by rw [eq,Nat.add_assoc _ r t],?_,limit.trans le⟩
  rw [run_add,PMF.mem_support_bind_iff]
  exact ⟨s,tail,path⟩

theorem trail_call (tr : Trail x P body entry unit j hj xs z k)
    (le : j ≤ i) (hi : i+1 < x.frames.length) : Call x P body entry unit i hi z k := by
  induction tr with
  | first last _ => omega
  | @step j _ child s u z y a prev turn ih =>
    obtain ⟨eq,adv⟩ := turn_free turn
    rcases le.eq_or_lt with rfl | lt
    · exact ⟨a,child,s,u,y,z,0,prev,turn,rfl,(PMF.mem_support_pure_iff ..).mpr rfl,adv⟩
    · exact (ih lt).extend turn.physical (eq.trans_le adv)

theorem traversal_call (tr : Traversal x P body entry unit xs z k)
    (hi : i+1 < x.frames.length) : Call x P body entry unit i hi z k := by
  obtain ⟨s,a,prev,last,rfl⟩ := tr
  exact (trail_call prev (Nat.zero_le _) hi).extend
    (by rw [last.run.1,PMF.mem_support_pure_iff]) (finish_free last).ge

/-- The reader library execution and the stochastic emission use the same
physical state u. The jump into the slot makes no further writes. -/
theorem Call.active (c : Conditions x entry d b)
    (a : Call x P body entry unit i hi z k) (bound : free z.mem ≤ x.firstFree + n*g) :
    ∃ r xs s u e w t,
      Trail x P body entry unit (i+1) hi xs s r ∧
      Turn x P body entry unit i hi xs s u e w ∧
      k = r + (scanTicks x (i+1) + (e.ticks+1)) + t ∧ z ∈ (run P t w).support ∧
      free u.mem ≤ free z.mem ∧ Active x d b g i hi xs u ∧
      Runs (SpineRise.window x.d n x.fieldBits) SpineRise.text s.mem
        (SpineRise.rawTicks s.mem) SpineRise.writes (fun v => v = u.mem) ∧
      PrefixIn SpineRise.text s.mem (SpineRise.rawTicks s.mem) SpineRise.writes ∧
      SameOutside SpineRise.writes s.mem u.mem ∧
      run P (SpineRise.rawTicks s.mem+1) s = PMF.pure u := by
  obtain ⟨r,ys,v,p,y,w,t,prev,turn,eq,path,le⟩ := a
  obtain ⟨lib,pre,fr,_,_,_,go⟩ := turn.scan.library c.start
  exact ⟨r,ys,v,p,y,w,t,prev,turn,eq,path,le,RisePrice.active c turn.request (le.trans bound),
    lib,pre,fr,go⟩

#print axioms turn_free
#print axioms traversal_call
#print axioms Call.active
end CVPRelease.RisePrice
