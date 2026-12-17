import ExactCVP.ReleaseTreeEdgeAdapter

/-! # Routing and peeling on one realized path

The local control lemma compares the given host with the same fragment
ending at the routing return. This also bounds the routing charge without
charging for unrelated instructions later in the caller.
-/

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

open RouteBatch (Batch Online Physical)

variable {b : Batch} {out final : b.Tape → State} {dur : b.Tape → ℕ}

theorem routing (h : RouteBatch.Valid b) (e : RouteBatch.Input b s.mem)
    (on : s.halted = false) (code : At P s.pc (RouteBatch.code s.pc))
    (call : Physical P s b out) (t : b.Tape) :
    Route P s.pc (s.pc+88) (RouteBatch.writes b) s (out t) (RouteBatch.ticks b) ∧
    (out t).time ≤ s.time + RouteBatch.timeBound b (s.pc+88) := by
  let C := RouteBatch.code s.pc
  let Q := EndLeaf.shortHost s.pc C
  have size : Q.length = s.pc+88 := by simp [Q,C,EndLeaf.shortHost,RouteBatch.length]
  obtain ⟨_,short⟩ := RouteBatch.placed h e on (EndLeaf.short_at s.pc C)
  have loc := EndLeaf.local_control (count := RouteBatch.ticks b) code
    (fun _ hi _ hu => (short.call.prefix_safe hi hu).1)
  have mem := call.call.physical (TapeRAM.tapeLaw_mem t)
  constructor
  · refine Route.of_run mem (call.call.live t) call.call.writes ?_
    intro i hi v hv
    obtain ⟨low,top,_⟩ := loc.2 i hi v hv
    rw [RouteBatch.length] at top
    exact ⟨low,top⟩
  · rw [loc.1 _ le_rfl] at mem
    rw [← size]
    exact (short.resources _ le_rfl _ mem).2.2.1

theorem peel_route {k : ℕ} {t : b.Tape} (on : s.halted = false)
    (code : At P s.pc (PeelRAM.code s.pc)) (p : RouteBatch.PeelExit P b t s z k) :
    Route P s.pc (s.pc+944) (PeelRAM.writes (b.source t) b.B) s z k := by
  have path := p.path.exactPath
  obtain ⟨u,_,ret⟩ := PickRow.returning on path.steps path.frame path.writes
  have runU := (ret.placed P code _ le_rfl).run
  rw [p.path.returned.span.run] at runU
  have same : z = u := (PMF.mem_support_pure_iff ..).mp
    (runU ▸ (show z ∈ (PMF.pure z).support from (PMF.mem_support_pure_iff ..).mpr rfl))
  subst u
  have route := Route.returning ret code
  rw [ret.pc,PeelRAM.program_size] at route
  exact route

noncomputable def onlineWrites (b : Batch) (t : b.Tape) :=
  RouteBatch.writes b ∪ PeelRAM.writes (b.source t) b.B

theorem online_route (h : RouteBatch.Valid b) (e : RouteBatch.Input b s.mem)
    (on : s.halted = false) (code : At P s.pc (RouteBatch.onlineCode s.pc))
    (call : Online P s b out final dur) (t : b.Tape) :
    Route P s.pc (s.pc+1032) (onlineWrites b t) s (final t) (RouteBatch.ticks b+dur t) ∧
    (final t).time ≤ s.time + RouteBatch.timeBound b (s.pc+88) +
      (b.u+(b.result t).length+1)*b.peelRate s.pc := by
  have site : At P (out t).pc (PeelRAM.code (out t).pc) := by
    rw [call.call.pc]
    exact code.second
  obtain ⟨first,time⟩ := routing h e on code.first call.toPhysical t
  have last := peel_route (call.call.live t) site (call.peel t)
  have pc := call.call.pc t
  refine ⟨?_,((call.peel t).time pc).trans (Nat.add_le_add_right time _)⟩
  exact (first.mono le_rfl (by omega : s.pc+88 ≤ s.pc+1032) Finset.subset_union_left).seq
    (last.mono (by omega) (by omega) Finset.subset_union_right)

theorem fixed_regs (h : RouteBatch.Valid b) (t : b.Tape) {q : ℕ}
    (lo : 116 ≤ q) (hi : q < 120) : q ∉ onlineWrites b t := by
  have := h.high
  rw [onlineWrites,Finset.mem_union,RouteBatch.mem_writes]
  exact not_or.mpr ⟨by omega,PeelRAM.writes_fixed (h.source t) h.free
    (.inr (.inr (.inr (.inr ⟨lo,hi⟩))))⟩

theorem append_kept {a : Args} (h : RouteBatch.Valid b) (app : AppendRegs a s.mem)
    (call : Online P s b out final dur) (t : b.Tape) :
    AppendRegs a (final t).mem := by
  have same (i : ℕ) (lo : 116 ≤ i) (hi : i < 120) :=
    call.frame t i (fixed_regs h t lo hi)
  constructor
  all_goals rw [same _ (by decide) (by decide)]
  exact app.cap
  exact app.prior
  exact app.acc
  exact app.remaining

theorem online_high {q : ℕ} (t : b.Tape) (hi : 256 < q) (hit : q ∈ onlineWrites b t) :
    b.p ≤ q ∧ q < PeelRAM.firstFree (b.source t) b.B := by
  have start : b.p ≤ b.free := by
    unfold RouteBatch.Batch.free RouteBatch.Batch.marks RouteBatch.Batch.paths
    omega
  have last : b.free ≤ PeelRAM.firstFree (b.source t) b.B := by
    have d := PeelRAM.descend_ptr (b.source t) b.j
    change b.free ≤ (PeelRAM.bottom (b.source t)).p at d
    rw [PeelRAM.firstFree,LayerInit.Source.root_cells]
    omega
  rcases Finset.mem_union.mp hit with r | p
  · rw [RouteBatch.mem_writes] at r
    omega
  · have part := PeelRAM.writes_high hi p
    exact ⟨start.trans part.1,part.2⟩

#print axioms routing
#print axioms peel_route
#print axioms online_route
#print axioms append_kept
#print axioms online_high

end CVPRelease.TreeEdge
