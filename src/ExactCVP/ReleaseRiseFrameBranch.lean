import ExactCVP.ReleaseRiseFrameRows

/-! # One supported worker execution between the fixed fragments -/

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

/-- A slot output. Its row count is determined by the actual list.
There is no constraint on restored registers or worker prefixes. -/
structure Inner (F pc : ℕ) (a : Memory) (xs : List (Coeff k)) (y : State) : Prop where
  pc_eq : y.pc = pc
  live : y.halted = false
  kept : Kept F a y.mem
  result : ∃ G R, Selected F G R xs y.mem

/-- A path through one emission. The only stochastic interval is from x to y. -/
structure Branch (H : Program) (slot : Slot) (F n : ℕ) (s x y z : State)
    (xs : List (Coeff k)) : Prop where
  site : Guest.Placed H s.pc (program slot s.pc)
  pre : Prologue H F s x
  worker : Guest.Placed H x.pc (slot x.pc)
  seen : y ∈ (run H n x).support
  inner : Inner F (resumePC slot s.pc) x.mem xs y
  post : Epilogue H F s.mem y z

theorem finish (site : Guest.Placed H s.pc (program slot s.pc)) (p : Prologue H F s x)
    (seen : y ∈ (run H n x).support) (out : Inner F (resumePC slot s.pc) x.mem xs y) :
    ∃ z, Branch H slot F n s x y z xs := by
  obtain ⟨_,worker,last⟩ := sites site
  rw [← p.pc] at worker
  rw [← out.pc_eq] at last
  obtain ⟨z,q⟩ := leave_placed (p.call.toSaved.keep out.kept) out.live last
  exact ⟨z,site,p,worker,seen,out,q⟩

namespace Branch

variable (q : Branch H slot F n s x y z xs)
include q

theorem pc : z.pc = s.pc + (program slot s.pc).length := by
  rw [q.post.pc,q.inner.pc_eq,exit_pc]

theorem result : ∃ G R, Selected F G R xs y.mem ∧ Output F G R s.mem xs z.mem := by
  obtain ⟨G,R,h⟩ := q.inner.result
  exact ⟨G,R,h,q.post.result.output h⟩

theorem read : TrimRAM.readRows k y.mem = xs ∧ readback k z.mem = xs := by
  obtain ⟨_,_,sel,out⟩ := q.result
  exact ⟨sel.read,out.toChild.read⟩

theorem supported : z ∈ (run H (31+n+31) s).support := by
  rw [run_add,run_add,q.pre.run_eq,PMF.pure_bind]
  exact (PMF.mem_support_bind_iff ..).mpr
    ⟨y,q.seen,by rw [q.post.run_eq,PMF.mem_support_pure_iff]⟩

theorem pure (law : run H n x = PMF.pure y) : run H (31+n+31) s = PMF.pure z := by
  rw [run_add,run_add,q.pre.run_eq,PMF.pure_bind,law,PMF.pure_bind,q.post.run_eq]

/-- The clock decomposition uses no upper bound, even for the slot. -/
theorem clock :
    z.time = s.time + (y.time-x.time) + 2 * spillCost F s.mem +
      (64 + 2 * addressBits F) + copyCost y.mem := by
  have mono := FasterSVP.RAM.run_time_mono H n x y q.seen
  have := q.pre.clock
  have := q.post.clock
  omega

theorem time (fit : savedWidth s.mem ≤ w) (out : outputWidth y.mem ≤ r)
    (mid : y.time ≤ x.time + budget) : z.time ≤ s.time + timeBound F w r budget := by
  have first := (q.pre.paid fit).time
  have last := (q.post.paid fit out).time
  unfold timeBound
  omega

theorem actual_time :
    z.time ≤ s.time + timeBound F (savedWidth s.mem) (outputWidth y.mem) (y.time-x.time) :=
  q.time le_rfl le_rfl (by omega)

end Branch

/-- A deterministic specialization with no supplied operand or price bounds. -/
theorem placed (h : Input F s.mem) (live : s.halted = false)
    (site : Guest.Placed H s.pc (program slot s.pc))
    (body : ∀ x : State, x.pc = s.pc+31 → x.halted = false → Call F s.mem x.mem →
      Guest.Placed H x.pc (slot x.pc) →
      ∃ y, run H n x = PMF.pure y ∧ Inner F (x.pc+(slot x.pc).length) x.mem xs y) :
    ∃ x y z, Branch H slot F n s x y z xs ∧ run H (31+n+31) s = PMF.pure z ∧
      z.pc = s.pc + (program slot s.pc).length ∧ z.halted = false ∧
      (∃ G R, Output F G R s.mem xs z.mem) ∧ readback k z.mem = xs ∧
      z.time ≤ s.time + timeBound F (savedWidth s.mem) (outputWidth y.mem) (y.time-x.time) ∧
      ∀ l, run H (31+n+31+l) s = run H l z := by
  obtain ⟨first,worker,_⟩ := sites site
  obtain ⟨x,p⟩ := enter_placed h live first
  rw [← p.pc] at worker
  obtain ⟨y,eq,out⟩ := body x p.pc p.live p.call worker
  rw [p.pc] at out
  have seen : y ∈ (run H n x).support := by rw [eq,PMF.mem_support_pure_iff]
  obtain ⟨z,q⟩ := finish site p seen out
  obtain ⟨G,R,_,result⟩ := q.result
  exact ⟨x,y,z,q,q.pure eq,q.pc,q.post.live,⟨G,R,result⟩,q.read.2,q.actual_time,
    fun l => by rw [run_add,q.pure eq,PMF.pure_bind]⟩

#print axioms finish
#print axioms Branch.supported
#print axioms Branch.pure
#print axioms Branch.clock
#print axioms Branch.actual_time
#print axioms placed

end CVPRelease.RiseFrame
