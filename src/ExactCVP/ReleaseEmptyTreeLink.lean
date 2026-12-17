import ExactCVP.ReleaseEmptyTreeConsumer

/-! # Saved controller words and the actual incoming concatenation -/

namespace CVPRelease.EmptyTree
open LinftySVP.Algorithm (Memory Program State run run_add bits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP CVP.BinaryFiber CVP.IntegerAveraging
open FlagImage (Stage Local)
open CVPRelease.Flow (Exit Segment)
open Guest (Clean)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)

variable {a : Args} {P : Program} {s : State} {v : a.Matrix → State}

/-- A placed execution includes the actual saved words even while the
matrix routine is borrowing the original controller registers. -/
theorem Prepared.saved (r : Prepared P s a v) :
    ∃ w ret, run P 8 s = PMF.pure w ∧ MatrixDraw.Input a.draw w.mem ∧
      Saved a w.mem ∧ MatrixDraw.Contract a.draw P w ret ∧
      (∀ j ≤ MatrixDraw.ticks a.draw, ∀ y ∈ (run P j w).support, Saved a y.mem) ∧
      ∀ M, MatrixDraw.Resident a.draw M (ret M).mem ∧
        run P 19 (ret M) = PMF.pure (v M) ∧
        (v M).mem 117 = s.mem 117 ∧ (v M).mem 118 = s.mem 118 ∧ (v M).mem 119 = s.mem 119 := by
  obtain ⟨w,ret,first,draw,last⟩ := r.calls
  obtain ⟨m,e,entry,saved⟩ := save_exact r.input
  have eq := same e.steps first.steps
  subst m
  refine ⟨w,ret,first.returned,entry,saved,draw,?_,?_⟩
  · intro j hj y hy
    have hi : 265 ≤ a.draw.p := r.input.high
    exact saved.keep (fun q b => draw.written.frame j hj y hy q
      (by rw [MatrixDraw.mem_writes]; omega))
  · intro M
    have b := r.ready M
    exact ⟨(last M).1.resident,(last M).2.returned,b.old.trans r.input.stored.symm,
      b.base.trans r.input.ptr.symm,b.left.trans r.input.remaining.symm⟩

/-- The caller can take the previous rows directly from the ABI. This
observation needs no input predicate on their contents and adds no scan
of those rows to the execution. -/
theorem room_from_input {m : Memory} (h : Input a m) (pos : 0 < a.left)
    (base : 256 < a.base) (bound : a.base+(a.old+a.B)*a.n ≤ a.p) :
    Room a (AppendRoots.readback a.n m) m := by
  have eq : AppendRoots.readback a.n m = List.ofFn (Edge.tableView m a.base a.old a.n) := by
    change List.ofFn (Edge.tableView m (m 118).toNat (m 117).toNat a.n) = _
    rw [h.ptr,h.stored,Int.toNat_natCast,Int.toNat_natCast]
  rw [eq]
  apply Room.of_quota pos base (List.length_ofFn) _ bound
  rw [PeelRAM.words_iff]
  intro i l
  rw [List.get_eq_getElem,List.getElem_ofFn]
  rfl

/-- The actual installed bridge has the same intermediate memory as
the two smaller exact runs. -/
theorem Prepared.reservation (r : Prepared P s a v) :
    ∃ w ret, MatrixDraw.Contract a.draw P w ret ∧
      ∀ M, ∃ u, Reserved a.draw.next a.n a.u u ∧
        Runs a.window marks (ret M).mem 9 markWrites (fun m => m = u) ∧
        Runs a.window (move install) u 10 (Transfers.touched install)
          (fun m => m = (v M).mem ∧ Ready a M m) ∧
        Runs a.window bridge (ret M).mem 19 bridgeWrites
          (fun m => m = (v M).mem ∧ Ready a M m) := by
  obtain ⟨w,ret,_,draw,last⟩ := r.calls
  refine ⟨w,ret,draw,fun M => ?_⟩
  obtain ⟨z,e,h,u,zero,p,q⟩ := bridge_exact r.input.high (last M).1
  have eq := same e.steps (last M).2.steps
  subst z
  exact ⟨u,zero,p.runs rfl,q.runs ⟨rfl,h⟩,e.runs ⟨rfl,h⟩⟩

#print axioms room_from_input
#print axioms Prepared.reservation
#print axioms Prepared.saved
end CVPRelease.EmptyTree
