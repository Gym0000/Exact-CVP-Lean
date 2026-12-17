import ExactCVP.ReleaseAuxLedgerRates

/-! # Physical consequences of the numerical ledger -/
namespace CVPRelease.AuxLedger

open LinftySVP.Algorithm (Program State instructionCost)
open LinftySVP.Algorithm.Structured (SameOutside)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open RSA.RAM.Lib (PrefixIn rg)
open RSA.RAM.Lib.Compose (Runs mem_rg)
open AuxEntry (Job Valid)
open AuxRequest (Original facts job)
open RiseLoop (Input Request base free)
open ListSpine (Entry Descent Ready desc variance price law ceiling)
open FlagImage (Stage)

variable {m n d H g a i unit grow b U F L : ℕ} {j : Job m n} {s v : State}
    {P : Program} {D : RootReturn.Data m n} {x : Input m n} {X : GramCore.Data m n}
    {y : GramCore.Column m} {xs : SpineLaw.Table} {hi : i+1 < x.frames.length}

/-- The inner implementation retains the separate physical prices. -/
theorem entry_part (ok : Valid j) (F L : ℕ) (s : State) :
    RiseFrame.enterBound F (RiseFrame.savedWidth s.mem) + AuxEntry.price ok (s.pc+31) ≤
      AuxSeal.charge ok F L s := by
  apply Nat.add_le_add_left
  unfold AuxSeal.price AuxSeal.setupFee
  exact (((Nat.le_add_right ..).trans (Nat.le_add_right ..)).trans
    (Nat.le_add_right ..)).trans (Nat.le_add_right ..)

/-- Two deterministic text runs at a real request. Their returned memories
are precisely those of the physical host at the indicated instruction
counts. The header and tables use the same cache, and the exact price
trace is for the same final state as the frame certificate. -/
theorem request_prefix (orig : Original x X y v)
    (allowed : GridSolve.allowed x.A d x.variance = true)
    (req : Request x P v unit i hi xs s) (high : 265 ≤ base s.mem)
    (h : Split (facts orig req high).1 (free s.mem) grow P.length s b U)
    (site : Guest.Placed P v.pc (AuxRequest.program v.pc)) :
    let ok := (facts orig req high).1
    let j := job x X y i hi xs s
    let F := free s.mem
    let E := AuxEntry.writes ok
    ∃ u z k W, let t := AuxEntry.ticks j k
      RiseFrame.Prologue P F s u ∧ u.pc = s.pc+31 ∧
      Runs (RiseFrame.beforeWindow F s.mem) RiseFrame.enter s.mem 31
        (RiseFrame.entryWrites F) (fun mem => mem = u.mem) ∧
      PrefixIn RiseFrame.enter s.mem 31 (RiseFrame.entryWrites F) ∧
      SameOutside (RiseFrame.entryWrites F) s.mem u.mem ∧
      AuxEntry.Execution ok P u z k ∧ z.pc = s.pc+1113 ∧
      Runs W AuxEntry.text u.mem t E (fun mem => mem = z.mem ∧ AuxEntry.Handoff ok mem) ∧
      PrefixIn AuxEntry.text u.mem t E ∧ SameOutside E u.mem z.mem ∧ WritePrefix P u t E ∧
      LinftySVP.Algorithm.run P (31+t) s = PMF.pure z ∧
      (∃ states ops, GaussRAM.PriceTrace P u z t states ops ∧
        z.time = u.time + ∑ r ∈ Finset.range t, instructionCost (states r).mem (ops r)) ∧
      31+t ≤ fee n d b U ∧ z.time ≤ s.time + fee n d b U := by
  intro ok j F E
  have located : Guest.Placed P s.pc (AuxSeal.wrapped s.pc) := by
    rw [req.location,← AuxRequest.install positioned]
    exact (RiseLoop.sites site).call
  obtain ⟨first,mid,_⟩ := RiseFrame.sites (slot := AuxSeal.program) located
  have start := AuxRequest.start orig req
  obtain ⟨u,save⟩ := RiseFrame.enter_placed start req.live first
  rw [← save.pc] at mid
  have entry := AuxRequest.input orig req high save.call save.live
  unfold AuxSeal.program AuxSeal.prelude at mid
  obtain ⟨z,k,e⟩ := AuxEntry.execute ok entry (Compile.placed_left (Compile.placed_left mid))
  obtain ⟨W,r⟩ := e.paid
  have go := SpineRAM.join_run save.run_eq e.returned
  have paid := (save.paid le_rfl).time
  obtain ⟨rows,rank⟩ := job_bounds orig allowed req
  have total : z.time ≤ s.time + fee n d b U := by
    have clock := r.cost
    rw [save.pc] at clock
    apply (clock.trans (Nat.add_le_add_right paid _)).trans
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left ((entry_part ok F P.length s).trans (h.charge_le rows rank)) _
  have ticks := PublicCopy.live_ticks
    (H := P) (s := s) (k := 31+AuxEntry.ticks j k) (by rw [go,PMF.mem_support_pure_iff]) r.live
  exact ⟨u,z,k,W,save,save.pc,save.path.runs rfl,save.path.writes,save.path.frame,
    e,by rw [e.pc,save.pc],r.toReturn.runs le_rfl ⟨rfl,e.handoff⟩,r.written,r.frame,r.stores,
    go,r.trace,Nat.le_of_add_le_add_left (ticks.trans total),total⟩

/-- Registers and the allocated interval are the only possible changes
at return. This statement concerns final memory, including the clean tail. -/
def changes (H top : ℕ) := rg 0 257 ∪ rg H (top-H)

theorem final_frame (entry : Entry D H g a s) {ys : ListSpine.children D}
    (out : Ready D H g a grow s ys v) :
    SameOutside (changes H (ceiling D H g a grow)) s.mem v.mem := by
  obtain ⟨F,_,lo,cap,_,_,feed⟩ := out.data
  intro r hr
  rw [changes,Finset.mem_union,mem_rg,mem_rg] at hr
  by_cases old : r < H
  · exact out.prior r (by omega) old
  exact (feed.clean r (show F ≤ r by omega)).trans (entry.save.clean r (by omega)).symm

/-- Local alternative when the caller has numerical caps for each job
directly. It applies without asking for the original cut test. -/
theorem run_of_split (entry : Entry D H g a s) (room : fee n D.d b U ≤ unit)
    (data : Across D H g a unit grow P s fun {j} ok u =>
      j.rows.length ≤ SpineBudget.rowLimit n D.d ∧ j.cur.cols ≤ SpineBudget.residual n D.d ∧
        Split ok (free u.mem) grow P.length u b U)
    (site : Guest.Placed P s.pc (ListSpine.program s.pc)) :
    ∃ μ, Stage P s (price D H g a unit grow s.pc) (law D)
      (fun ys z => z.pc = s.pc+5459 ∧ Ready D H g a grow s ys z) μ ∧
      μ.map (fun e => RiseLoop.readRows (SpineLaw.rank D.A (variance D)) e.state.mem) = law D :=
  ListSpine.run positioned entry
    (fun v pc r => budget_of_split r.original room (data v pc r)) site

#print axioms RiseFrame.enter
#print axioms AuxEntry.text
#print axioms entry_part
#print axioms request_prefix
#print axioms final_frame
#print axioms run_of_split

end CVPRelease.AuxLedger
