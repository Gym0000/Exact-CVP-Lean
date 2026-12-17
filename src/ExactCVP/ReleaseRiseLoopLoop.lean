import ExactCVP.ReleaseRiseLoopTurn

/-! # The backward induction and the original-frame return -/
namespace CVPRelease.RiseLoop

open LinftySVP.Algorithm (State Program run run_add)
open LinftySVP.Algorithm.Structured (At)
open RSA.RAM.Lib
open SpineLaw (Table terminal Width)
open FlagImage (Stage)
open CVPRelease.Flow (Exit)

variable {m n j unit k : ℕ} {x : Input m n} {P body : Program}
  {entry s z : State} {xs : Table}

/-- The cost after exactly i calls of the one emission image. -/
noncomputable def partialCost (x : Input m n) (unit pc i : ℕ) :=
  bootCost x.firstFree + i * turnCost x unit pc

/-- At each possible header the law already equals the corresponding
suffix experiment. There is one more physical read to do even at j = 0. -/
theorem headers (h : Start x entry) (place : Sites P body entry.pc)
    (single : Single x P body entry unit) (i : ℕ) (hj : j < x.frames.length)
    (index : j+1+i = x.frames.length) :
    ∃ μ, Paid P entry (partialCost x unit entry.pc i) (x.dist j)
      (Trail x P body entry unit j hj) μ := by
  induction i generalizing j with
  | zero =>
    obtain ⟨s,b⟩ := booted h place
    rw [x.dist_last index,partialCost,Nat.zero_mul,Nat.add_zero]
    exact Paid.point b.path.run_eq b.path.live b.path.paid terminal (Trail.first index b)
  | succ i ih =>
    have more : j+1 < x.frames.length := by omega
    obtain ⟨_,p⟩ := ih more (by omega)
    rw [x.dist_step more,partialCost,Nat.succ_mul,← Nat.add_assoc]
    exact p.follow _ (fun _ _ prev => turn h place single prev)

/-- The final test falls through to the exit jump. No slot assumptions occur
in this part of the proof. -/
structure Finish (x : Input m n) (P body : Program) (entry : State) (unit : ℕ)
    (s z : State) : Prop where
  path : ∃ u, Scan x P entry.pc 0 x.length.1 s u ∧
    Jump P 164 (donePC body entry.pc) (cursorBits x unit) u z
  location : z.pc = donePC body entry.pc

theorem finish (h : Start x entry) (place : Sites P body entry.pc)
    (a : Head x entry unit 0 x.length.1 xs s) : ∃ z, Finish x P body entry unit s z := by
  obtain ⟨u,first⟩ := scan h place a
  have fetch : P[u.pc]? = some (.jmpPos 164 (donePC body entry.pc)) := by
    rw [first.branch,ite_eq_right (by decide)]; exact place.leave
  obtain ⟨z,last,loc⟩ := jump_free (a.bank.keep first.frame) first.live fetch
  exact ⟨z,⟨u,first,last⟩,loc⟩

theorem Finish.run (a : Finish x P body entry unit s z) :
    run P 33 s = PMF.pure z ∧ z.halted = false ∧
    z.time ≤ s.time + finishCost x body unit entry.pc := by
  obtain ⟨u,r,b⟩ := a.path
  have eq : scanTicks x 0 = 32 := by rw [scanTicks,SpineRise.ticks_zero]
  have go := SpineRAM.join_run r.go b.go
  rw [eq] at go
  exact ⟨go,b.live,(b.paid.trans (Nat.add_le_add_right r.paid _)).trans_eq (Nat.add_assoc ..)⟩

/-- Physical state delivered to the original forest, with the table indexed
by the rank of the original cut. -/
structure Output (x : Input m n) (body : Program) (entry : State) (unit : ℕ)
    (xs : Table) (z : State) : Prop where
  location : z.pc = entry.pc + (program body entry.pc).length
  live : z.halted = false
  bank : Bank x entry unit xs z.mem
  width : Width (SpineLaw.rank x.A x.variance) xs
  current : SpineRise.Result x.d x.seed x.frames 0 x.length.1 z.mem
  mode : SpineRise.Original z.mem

theorem Finish.output (a : Finish x P body entry unit s z)
    (r : Head x entry unit 0 x.length.1 xs s) : Output x body entry unit xs z := by
  obtain ⟨u,f,b⟩ := a.path
  refine ⟨a.location.trans (return_address ..),b.live,?_,?_,?_,?_⟩
  · rw [b.same]; exact r.bank.keep f.frame
  · rw [← x.rank]; exact r.width
  · rw [b.same]; exact f.result
  · rw [b.same]; exact f.result.choice.original rfl

/-- All the visits leading to this very exit, sharing its exact fuel. -/
def Traversal (x : Input m n) (P body : Program) (entry : State) (unit : ℕ)
    (xs : Table) (z : State) (ticks : ℕ) : Prop :=
  ∃ s k, Trail x P body entry unit 0 x.length.1 xs s k ∧
    Finish x P body entry unit s z ∧ ticks = k+33

theorem Traversal.output (a : Traversal x P body entry unit xs z k) (h : Start x entry) :
    Output x body entry unit xs z := by
  obtain ⟨_,_,prev,last,_⟩ := a
  exact last.output (prev.head h)

/-- A charge using the actual count, with the original frame accounted for
separately. -/
noncomputable def cost (x : Input m n) (body : Program) (unit pc : ℕ) :=
  partialCost x unit pc (x.frames.length-1) + finishCost x body unit pc

theorem cost_le (x : Input m n) (body : Program) (unit pc : ℕ) :
    cost x body unit pc ≤ budget x body unit pc := by
  have len := x.length
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega :
    x.frames.length-1 ≤ n)) _) _

theorem execute (h : Start x entry) (site : At P entry.pc (program body entry.pc))
    (single : Single x P body entry unit) :
    ∃ μ, Paid P entry (cost x body unit entry.pc) (x.dist 0)
      (Traversal x P body entry unit) μ := by
  have place := sites site
  obtain ⟨_,p⟩ := headers h place single (x.frames.length-1) x.length.1 (by
    have := x.length; omega)
  refine p.after ?_
  intro e _ prev
  obtain ⟨z,g⟩ := finish h place (prev.head h)
  exact ⟨z,33,g.run.1,g.run.2.1,g.run.2.2,_,_,prev,g,rfl⟩

#print axioms headers
#print axioms Finish.run
#print axioms execute
end CVPRelease.RiseLoop
