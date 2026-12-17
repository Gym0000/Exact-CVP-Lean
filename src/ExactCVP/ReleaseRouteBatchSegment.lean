import ExactCVP.ReleaseRouteBatchOnline

/-! # The varying return time of the composed fragment -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, State → CPU, Program → Image,
  run → execute, bits → mag, addressBits → addrBits

namespace CVPRelease.RouteBatch
open CVP CVP.BinaryFiber CVP.IntegerAveraging CVP.PairStream
open Edge (ExactRun)

variable {P : Image} {s z : CPU} {a : Batch} {out final : a.Tape → CPU}
  {duration : a.Tape → ℕ} {i q : ℕ}

noncomputable def onlineExits (a : Batch) (final : a.Tape → CPU) (duration : a.Tape → ℕ) :
    PMF (Flow.Exit a.Tape) :=
  (CVP.Poisson.uniform a.Tape).map fun t => ⟨t,final t,ticks a + duration t⟩

namespace Online
variable (r : Online P s a out final duration)
include r

theorem exit_pc (t : a.Tape) : (final t).pc = s.pc+1032 := by
  have pc : (final t).pc = (out t).pc+944 := (r.peel t).path.returned.pc
  rw [pc,r.call.pc]

theorem resume (n : ℕ) (hn : a.onlineTicks ≤ n) :
    execute P n s = (CVP.Poisson.uniform a.Tape).bind fun t =>
      execute P (n-(ticks a+duration t)) (final t) := by
  unfold Batch.onlineTicks at hn
  conv_lhs => rw [← Nat.add_sub_of_le (show ticks a ≤ n by omega), r.toPhysical.resume]
  apply congrArg (CVP.Poisson.uniform a.Tape).bind
  funext t
  have := (r.peel t).ticks
  rw [show n-ticks a = duration t+(n-(ticks a+duration t)) by omega,
    LinftySVP.Algorithm.run_add,(r.peel t).path.returned.span.run, PMF.pure_bind]

theorem segment : Flow.Segment P s a.onlineTicks (onlineExits a final duration) := by
  constructor
  · intro x hx
    obtain ⟨t,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
    exact Nat.add_le_add_left (r.peel t).ticks _
  · intro x hx
    obtain ⟨t,ht,rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
    change final t ∈ (execute P (ticks a + duration t) s).support
    rw [r.toPhysical.resume]
    apply (PMF.mem_support_bind_iff ..).mpr
    refine ⟨t,ht,?_⟩
    rw [(r.peel t).path.returned.span.run]
    exact (PMF.mem_support_pure_iff ..).mpr rfl
  · intro n hn
    rw [onlineExits,PMF.bind_map]
    exact r.resume n hn

/-- All input and routing cells survive every subsequent pass, including
the early quota exit. -/
theorem peel_frame (t : a.Tape) (hi : i ≤ duration t)
    (hz : z ∈ (execute P i (out t)).support) (high : 256 < q) (earlier : q < a.free) :
    z.mem q = (out t).mem q :=
  (r.peel t).path.high_frame hi hz high (.inl earlier)

theorem frame (t : a.Tape) :
    SameOutside (writes a ∪ PeelRAM.writes (a.source t) a.B) s.mem (final t).mem :=
  ((r.toPhysical.frame t).mono Finset.subset_union_left).trans
    ((r.peel t).path.exactPath.frame.mono Finset.subset_union_right)

theorem preserve (t : a.Tape) (high : 256 < q)
    (away : q < a.p ∨ PeelRAM.firstFree (a.source t) a.B ≤ q) :
    (final t).mem q = s.mem q := by
  have start : a.p ≤ a.free := by unfold Batch.free Batch.marks Batch.paths; omega
  have top : a.free ≤ PeelRAM.firstFree (a.source t) a.B := by
    have d := PeelRAM.descend_ptr (a.source t) a.j
    change a.free ≤ (PeelRAM.bottom (a.source t)).p at d
    rw [PeelRAM.firstFree, LayerInit.Source.root_cells]
    omega
  have fr := (r.peel t).path.exactPath.frame
  refine (fr q ?_).trans (high_frame (r.toPhysical.frame t) high (by omega))
  intro hit
  have h := PeelRAM.writes_high high hit
  change a.free ≤ q ∧ _ at h
  omega

theorem stored (h : Valid a) (t : a.Tape) :
    TapeRAM.Resident (final t).mem a.p t ∧
    Pilot.B.KeysAt (final t).mem a.paths (a.route t) := by
  have frame := (r.peel t).path.exactPath.frame
  have same (q : ℕ) (hi : 256 < q) (lo : q < a.free) :
      (final t).mem q = (out t).mem q := by
    apply frame
    intro hit
    exact lo.not_ge (PeelRAM.writes_high hi hit).1
  have hi := (r.handoff t).valid.pathsHigh
  change 256 < a.paths at hi
  have base := h.high
  constructor
  · intro i
    refine (same _ (by omega) ?_).trans ((r.handoff t).tape i)
    unfold Batch.free Batch.marks Batch.paths
    omega
  · intro i
    refine (same (a.paths+i.val) (by omega) ?_).trans ((r.handoff t).get i).1
    unfold Batch.free Batch.marks
    omega

theorem joint (h : Valid a) :
    (onlineExits a final duration).map (fun x =>
      (List.ofFn (fun i : Fin a.u => (x.state.mem (a.paths+i.val)).toNat),
        PeelRAM.readback a.n x.state.mem)) =
    (CVP.Poisson.uniform a.Tape).map (fun t =>
      ((a.records t).map RouteWord.route, a.result t)) := by
  rw [onlineExits,PMF.map_comp]
  apply congrArg (CVP.Poisson.uniform a.Tape).map
  funext t
  refine Prod.ext ?_ (r.peel t).value
  change List.ofFn (fun i : Fin a.u => ((final t).mem (a.paths+i.val)).toNat) = _
  rw [← a.route_order]
  apply congrArg List.ofFn
  funext i
  exact (congrArg Int.toNat ((r.stored h t).2 i)).trans (Int.toNat_natCast _)

end Online

#print axioms Online.exit_pc
#print axioms Online.resume
#print axioms Online.peel_frame
#print axioms Online.frame
#print axioms Online.stored
#print axioms Online.segment
#print axioms Online.preserve
#print axioms Online.joint

end CVPRelease.RouteBatch
