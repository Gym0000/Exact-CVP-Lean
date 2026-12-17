import ExactCVP.ReleaseTreeEdgeJoint

/-! # Effective writes and metering through the branch's own last instruction -/

namespace CVPRelease.TreeEdge

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVPRelease.Flow (Segment Exit)
open LeafBatch (Job Row Route)
open FlagImage (Stage)
open CVP.IntegerAveraging (Vec)

variable {d r D c : ℕ} {J : Job d r D c} {P : Program} {s z : State}

variable {a : Args} {y : Exit (Sample (15*d+r))} {ν : PMF (Exit (Sample (15*d+r)))}

/-- Only the mark producer's two temporary arrays, the output interval
and the bank can be written. The endpoint comes from the actual peel. -/
def writes (J : Job d r D c) (endPtr : ℕ) :=
  markWrites J 0 J.k ∪ (Finset.range 257 ∪ rg J.stop (endPtr-J.stop))

theorem writes_old (b : J.Layout) {q endPtr : ℕ} (hi : 256 < q) (lo : q < floorAddr J) :
    q ∉ writes J endPtr := by
  have before : q < J.stop := (lo.trans_le (floor_le b)).trans_le (Nat.le_add_right ..)
  rw [writes,Finset.mem_union,Finset.mem_union,Finset.mem_range,mem_rg]
  exact not_or.mpr ⟨mark_away b hi lo,by omega⟩

theorem writes_after (b : J.Layout) {q endPtr : ℕ} (le : J.stop ≤ endPtr)
    (after : endPtr ≤ q) : q ∉ writes J endPtr := by
  have := b.high
  have := b.tape
  have := b.tmp
  simp only [writes,markWrites,Finset.mem_sdiff,LeafBatch.area,J.ptr_zero,
    Finset.mem_union,Finset.mem_range,mem_rg]
  unfold Job.stop Job.ptr at le
  omega

private theorem regs_sub {endPtr : ℕ} : regs ⊆ writes J endPtr := by
  intro q hit
  rw [mem_regs] at hit
  exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_range.mpr (by omega)))

private theorem online_sub {xs : List (Row (15*d+r))} {t : (batch J a xs).Tape}
    {endPtr : ℕ} (last : endPtr = PeelRAM.firstFree ((batch J a xs).source t) a.B) :
    onlineWrites (batch J a xs) t ⊆ writes J endPtr := by
  intro q hit
  apply Finset.mem_union_right
  by_cases h : 256 < q
  · have lo : J.stop ≤ q ∧ q < endPtr := last.symm ▸ online_high t h hit
    exact Finset.mem_union_right _ (mem_rg.mpr ⟨lo.1,by omega⟩)
  · exact Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))

/-- One trace includes the producer, the eleven copies, the routing
writer and its decoder, and the exact deterministic peel suffix. -/
theorem Branch.route (p : Branch J a P s y) (b : J.Layout) :
    Route P J.pc (J.pc+1608) (writes J (y.state.mem 115).toNat) s y.state y.ticks ∧
    y.state.time ≤ s.time + price J a y.value.output.length := by
  cases p with
  | @done x v out final dur hist _ l site call t =>
    let u := batch J a x.value
    have first := hist.result b
    obtain ⟨route,time⟩ := online_route l.valid l.input l.paid.live site call t
    have last : ((final t).mem 115).toNat = PeelRAM.firstFree (u.source t) a.B := by
      rw [(call.peel t).free,Int.toNat_natCast]; rfl
    have pc := l.pc
    have mid := first.pc
    constructor
    · exact ((producer_route b hist).mono le_rfl (by omega : J.pc+565 ≤ J.pc+1608)
        Finset.subset_union_left).seq
        (((Route.charged l.paid).mono (by omega) (by omega) regs_sub).seq
          (route.mono (by omega) (by omega) (online_sub last)))
    · change (final t).time ≤ s.time + price J a (u.result t).length
      rw [pc,(route_bound (a := a) first.length).2] at time
      have rate := peel_bound (a := a) first.length first.data
      have len : u.u = J.k := first.length
      change (final t).time ≤ v.time + (J.k+1)*routePrice J a +
        (u.u+(u.result t).length+1)*u.peelRate (J.pc+576) at time
      rw [len] at time
      have cost := l.paid.cost.trans (Nat.add_le_add_right first.clock _)
      unfold price
      simp only [← Nat.add_assoc]
      exact time.trans (Nat.add_le_add (Nat.add_le_add_right cost _) (Nat.mul_le_mul_left _ rate))

/-- A prefix of the stopped trace is a host run, with the same charge,
peak and caller frame. No bound for one branch is used as another
branch's running time. -/
structure Accounting (J : Job d r D c) (a : Args) (P : Program) (s : State)
    (y : Exit (Sample (15*d+r))) : Prop where
  frame : SameOutside (writes J (y.state.mem 115).toNat) s.mem y.state.mem
  time : y.state.time ≤ s.time + price J a y.value.output.length
  path : ∃ q op,
    LeafBatch.Trace P J.pc (J.pc+1608) (writes J (y.state.mem 115).toNat) s y.state y.ticks q op ∧
    y.state.time = s.time + ∑ i ∈ Finset.range y.ticks, instructionCost (q i).mem (op i) ∧
    y.state.peak = max s.peak ((Finset.range y.ticks).sup fun i => space (q (i+1)).mem) ∧
    ∀ j ≤ y.ticks, q j ∈ (run P j s).support ∧
      SameOutside (writes J (y.state.mem 115).toNat) s.mem (q j).mem ∧
      (∀ i, 256 < i → i < floorAddr J → (q j).mem i = s.mem i) ∧
      (q j).time ≤ s.time+price J a y.value.output.length ∧
      (q j).peak ≤ TapeRAM.baseline s+2*price J a y.value.output.length ∧
      space (q j).mem ≤ TapeRAM.baseline s+2*price J a y.value.output.length

theorem Branch.account (p : Branch J a P s y) (b : J.Layout) : Accounting J a P s y := by
  obtain ⟨r,time⟩ := p.route b
  obtain ⟨q,op,tr⟩ := r.trace
  obtain ⟨fees,_,peak⟩ := tr.fees time
  refine ⟨route_frame r,time,q,op,tr,fees,peak,fun j hj => ?_⟩
  obtain ⟨mem,fr,tm,pk,sp⟩ := tr.during time hj
  exact ⟨mem,fr,fun i hi lo => fr i (writes_old b hi lo),tm,pk,sp⟩

#print axioms writes
#print axioms writes_old
#print axioms writes_after
#print axioms Branch.route
#print axioms Branch.account

end CVPRelease.TreeEdge
