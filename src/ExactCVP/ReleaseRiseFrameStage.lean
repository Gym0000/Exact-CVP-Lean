import ExactCVP.ReleaseRiseFrameBranch

/-! # The conditional worker law and the joint law of return ticks -/

namespace CVPRelease.RiseFrame

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured (SameOutside At fragment fragment_seq fragment_length)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spill (Reg)
open Spec (Coeff)
open FlagImage (Local Stage)

open LinftySVP.Algorithm (run_add)
variable {F G R k w i j : ℕ} {m u v a b : Memory} {W : Window}
  {H : Program} {s t x y z : State} {xs : List (Coeff k)}
variable {slot : Slot} {n r budget : ℕ}
open CVPRelease.Flow (Exit Segment)

variable {p : PMF (List (Coeff k))} {μ : PMF (Exit (List (Coeff k)))}

/-- The observation carries the same value and the exact increased tick count. -/
def extend {α : Type} (f : Exit α → State) (e : Exit α) : Exit α :=
  ⟨e.value,f e,31+e.ticks+31⟩

def Delivered (H : Program) (slot : Slot) (F : ℕ) (s : State)
    (xs : List (Coeff k)) (z : State) : Prop :=
  z.pc = s.pc + (program slot s.pc).length ∧ z.halted = false ∧
  (∃ G R, Output F G R s.mem xs z.mem) ∧ readback k z.mem = xs ∧
  ∃ x y n, Branch H slot F n s x y z xs

def Bounded (F pc r : ℕ) (a : Memory) (xs : List (Coeff k)) (y : State) : Prop :=
  Inner F pc a xs y ∧ outputWidth y.mem ≤ r

theorem Branch.delivered (q : Branch H slot F n s x y z xs) :
    Delivered H slot F s xs z := by
  obtain ⟨G,R,_,out⟩ := q.result
  exact ⟨q.pc,q.post.live,⟨G,R,out⟩,q.read.2,x,y,n,q⟩

/-- Run the host for any longer observation horizon. The worker's
continuation is exactly the placed suffix followed by the host. -/
theorem extend_segment (mid : Segment H x budget μ) (first : run H 31 s = PMF.pure x)
    {f : Exit (List (Coeff k)) → State}
    (branches : ∀ e ∈ μ.support, Branch H slot F e.ticks s x e.state (f e) e.value) :
    Segment H s (timeBound F w r budget) (μ.map (extend f)) := by
  have large : 31+budget+31 ≤ timeBound F w r budget := by
    rw [time_formula]
    omega
  constructor
  · intro j hj
    obtain ⟨e,he,rfl⟩ := (PMF.mem_support_map_iff ..).mp hj
    have := mid.bounded e he
    change 31+e.ticks+31 ≤ _
    omega
  · intro j hj
    obtain ⟨e,he,rfl⟩ := (PMF.mem_support_map_iff ..).mp hj
    exact (branches e he).supported
  · intro N hN
    rw [show N = 31+(N-31) by omega,run_add,first,PMF.pure_bind,mid.resume _ (by omega),
      PMF.bind_map]
    apply CVPRelease.Flow.bind_on
    intro e he
    change run H (N-31-e.ticks) e.state = run H (31+(N-31)-(31+e.ticks+31)) (f e)
    have := mid.bounded e he
    rw [show N-31-e.ticks = 31+(31+(N-31)-(31+e.ticks+31)) by omega,
      run_add,(branches e he).post.run_eq,PMF.pure_bind]

theorem compose (site : Guest.Placed H s.pc (program slot s.pc)) (pre : Prologue H F s x)
    (fit : savedWidth s.mem ≤ w)
    (mid : Stage H x budget p (Bounded F (resumePC slot s.pc) r x.mem) μ) :
    ∃ f : Exit (List (Coeff k)) → State,
      (∀ e ∈ μ.support, Branch H slot F e.ticks s x e.state (f e) e.value) ∧
      Stage H s (timeBound F w r budget) p (Delivered H slot F s) (μ.map (extend f)) := by
  obtain ⟨f,branches⟩ := Adaptive.select_on μ
    (fun e z => Branch H slot F e.ticks s x e.state z e.value) (fun e he =>
      finish site pre (mid.segment.physical e he) (mid.post e he).1.1)
  refine ⟨f,branches,extend_segment mid.segment pre.run_eq branches,?_,?_⟩
  · rw [PMF.map_comp]
    exact mid.law
  · intro j hj
    obtain ⟨e,he,rfl⟩ := (PMF.mem_support_map_iff ..).mp hj
    have br := branches e he
    exact ⟨br.delivered,br.time fit (mid.post e he).1.2 (mid.post e he).2⟩

/-- An arbitrary positioned slot, for one specific input law. The slot budget
accounts for the worker alone. The interface bounds only returned word widths. -/
def Worker (H : Program) (slot : Slot) (F r budget : ℕ) (s : State)
    (p : PMF (List (Coeff k))) : Prop :=
  ∀ x : State, x.pc = s.pc+31 → x.halted = false → Call F s.mem x.mem →
    Guest.Placed H x.pc (slot x.pc) →
    ∃ μ, Stage H x budget p (Bounded F (x.pc+(slot x.pc).length) r x.mem) μ

theorem stage (h : Input F s.mem) (live : s.halted = false)
    (site : Guest.Placed H s.pc (program slot s.pc))
    (worker : Worker H slot F r budget s p) :
    ∃ ν, Stage H s (timeBound F (savedWidth s.mem) r budget) p (Delivered H slot F s) ν ∧
      ν.map (fun e => readback k e.state.mem) = p ∧
      ∃ x μ, Prologue H F s x ∧
        Stage H x budget p (Bounded F (resumePC slot s.pc) r x.mem) μ ∧
        ∃ f, ν = μ.map (extend f) ∧
          ∀ e ∈ μ.support, Branch H slot F e.ticks s x e.state (f e) e.value := by
  obtain ⟨first,pl,_⟩ := sites site
  obtain ⟨x,pre⟩ := enter_placed h live first
  rw [← pre.pc] at pl
  obtain ⟨μ,mid⟩ := worker x pre.pc pre.live pre.call pl
  rw [pre.pc] at mid
  obtain ⟨f,br,all⟩ := compose site pre le_rfl mid
  refine ⟨_,all,?_,x,μ,pre,mid,f,rfl,br⟩
  exact Eq.trans (CVPRelease.Repeat.map_on fun e he => (all.post e he).1.2.2.2.1) all.law

#print axioms extend_segment
#print axioms compose
#print axioms stage

end CVPRelease.RiseFrame
