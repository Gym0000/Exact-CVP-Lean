import ExactCVP.ReleaseListMeterFixture

/-! # A full cut at the first record executes no auxiliary slot -/

namespace CVPRelease.ListMeter.Boundary

open LinftySVP.Algorithm (State Program)
open FlagImage (Local)
open RootReturn (Data)
open ListSpine (Entry Descent Ready desc seed variance pick ceiling children)
open SpineLaw (terminal rank read)
open RiseLoop (base free)

variable {m n H g a b : ℕ} {D : Data m n} {s v : State} {P : Program}

theorem singleton (cut : (pick D).cut.val = n) (H g a : ℕ) :
    (desc D H g a).frames.length = 1 ∧ ceiling D H g a 0 = H+20 := by
  have stop : (Spine.call (CVPBase.gsLengthSq D.A) 0 (variance D) n).result.variance = none := by
    rw [SpineLaw.initial_step]
    exact (Projector.step_none_iff ..).mpr cut
  have len : (desc D H g a).frames.length = 1 := by
    change (Spine.plan (CVPBase.gsLengthSq D.A) (variance D) n).length = 1
    rw [SpineRAM.singleton_plan stop]
    rfl
  exact ⟨len,by rw [ceiling_eq,len,Nat.mul_zero,Nat.add_zero]⟩

/-- With a single record the actual installed body is bypassed. The child
has one row of stride zero and the return cursor attains the ceiling. -/
theorem skip (down : Descent D H g a P s v)
    (site : Guest.Placed P v.pc (AuxRequest.program v.pc)) (cut : (pick D).cut.val = n) :
    ∃ (u : State) (xs : children D), LinftySVP.Algorithm.run P 37 v = PMF.pure u ∧
      Local P v u (RiseLoop.cost (desc D H g a) AuxRequest.body 0 v.pc) ∧
      xs.length = 1 ∧ free u.mem = ceiling D H g a 0 ∧
      AuxRequest.Result (desc D H g a) v 0 0 xs u := by
  let x := desc D H g a
  have start := down.original.start
  have one := RiseLoop.full_cut start cut
  obtain ⟨u,go,complete,out,fr,ptr,_⟩ :=
    RiseLoop.no_aux (body := AuxRequest.body) start site one
  have charged := complete.charged ⟨terminal,u,37⟩ ((PMF.mem_support_pure_iff ..).mpr rfl)
  have top : v.mem 217 = (x.firstFree : ℤ) := start.output.cursor
  have finish : free u.mem = ceiling D H g a 0 := by
    rw [free,fr,top,Int.toNat_natCast,ceiling,Nat.mul_zero,Nat.add_zero]
  have high : 265 ≤ base u.mem := by
    rw [base,ptr,top,Int.toNat_natCast]
    exact down.original.layout.front
  let xs := read (rank x.A x.variance) terminal
  refine ⟨u,xs,go,⟨⟨37,charged.2.2.2.1,go⟩,charged.2.2.1,out.live⟩,
    rfl,finish,?_,out.table.1,high,finish.le⟩
  change RiseLoop.Output x AuxRequest.body v 0 (SpineLaw.erase (read (rank x.A x.variance) terminal)) u
  rw [SpineLaw.erase_read out.width]
  exact out

/-- This boundary case executes all three pieces in the given host.
It needs neither the relocation identity nor a slot budget. -/
theorem full_cut (entry : Entry D H g a s) (h : Bounds D H g a s.pc 0 b)
    (site : Guest.Placed P s.pc (ListSpine.program s.pc)) (cut : (pick D).cut.val = n) :
    let k := DownStart.fuel (CVPBase.gsLengthSq D.A) (variance D)
      (LevelReuse.prepare D.A D.t) (seed D)
    let R := RiseLoop.cost (desc D H g a) AuxRequest.body 0 (s.pc+285)
    ListSpine.price D H g a 0 0 s.pc ≤ Unit b + R ∧
    ∃ z xs, LinftySVP.Algorithm.run P (46+k+37+22) s = PMF.pure z ∧
      z.pc = s.pc+5459 ∧ Local P s z (Unit b + R) ∧
      xs.length = 1 ∧ Ready D H g a 0 s xs z ∧ z.mem 257 = s.mem 257 := by
  intro k R
  unfold ListSpine.program at site
  obtain ⟨_,v,_,_,_,_,_,_,_,go,first,pc,down⟩ := start_library entry h (Compile.placed_left site)
  have more := Compile.placed_right site
  rw [ListSpine.descend_length,← pc] at more
  obtain ⟨u,xs,back,paid,len,_,result⟩ := skip down (Compile.placed_left more) cut
  have last := Compile.placed_right more
  rw [AuxRequest.program_length,pc] at last
  have here : Guest.Placed P u.pc (DownStart.exitProgram u.pc) := by
    rw [return_pc down result]
    exact last
  obtain ⟨_,_,_,_,z,exit,_,fee,loc,ready⟩ := finish_library h down result here
  rw [pc] at paid
  have all := (first.join paid).join fee
  rw [add_right_comm] at all
  have hi := entry.save.inputs.high
  exact ⟨h.price_le entry.full le_rfl,z,xs,
    SpineRAM.join_run (SpineRAM.join_run go back) exit,loc,all,len,ready,ready.prior.gap hi⟩

#print axioms singleton
#print axioms skip
#print axioms full_cut

end CVPRelease.ListMeter.Boundary
