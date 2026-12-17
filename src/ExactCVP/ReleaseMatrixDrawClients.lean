import ExactCVP.ReleaseMatrixDrawLayer

open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm (Memory State Program run run_add bits addressBits)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber

namespace CVPRelease.MatrixDraw

def withMiddle : Text := .seq text LayerInit.middle
def withRoot : Text := .seq text LayerInit.root

theorem middle_size : (lowered withMiddle).size = 139 := rfl
theorem root_size : (lowered withRoot).size = 139 := rfl

/-- Joint execution when an already resident batch is to be processed
immediately. The second stage can be either of the two layer initializers. -/
structure Linked (a : Params) (b : Batch) (P : Program) (s : State)
    (mid final : a.Matrix → State) : Prop where
  drawn : Drawn a P s mid
  segment : Flow.Segment P s (ticks a+LayerInit.ticks b.u)
    (TapeRAM.exits (law a.d a.m) final (ticks a+LayerInit.ticks b.u))
  lawEq : run P (ticks a+LayerInit.ticks b.u) s = (law a.d a.m).map final
  during : ∀ M, ∀ i ≤ LayerInit.ticks b.u, ∀ z ∈ (run P i (mid M)).support,
    Resident a M z.mem
  pc : ∀ M, (final M).pc = s.pc+139
  live : ∀ M, (final M).halted = false
  charge : ∀ M, RouteKeysRAM.Paid P s (final M) (ticks a+LayerInit.ticks b.u)
  count : Uses P s (ticks a+LayerInit.ticks b.u) a.area
  arrays : (run P (ticks a+LayerInit.ticks b.u) s).map (readback a.d a.m) =
    (law a.d a.m).map (material a.d a.m a.j)

variable {a : Params} {b : Batch} {P : Program} {s : State} {mid final : a.Matrix → State}

theorem compose_layer {t : Text} {c lanes : ℕ} {post : a.Matrix → Memory → Prop}
    (high : 257 < a.p) (h : Drawn a P s mid)
    (installed : At P s.pc (TapeRAM.image (.seq text t) s.pc))
    (clean : coinFree (lowered t) = true)
    (paths : ∀ M, LayerInit.Placed P (mid M) (source a b s.mem M) c lanes t (post M) (final M)) :
    Linked a b P s mid final := by
  have later (M : a.Matrix) :
      run P (LayerInit.ticks b.u) (mid M) = PMF.pure (final M) :=
    (paths M).returned.span.run
  have lawEq : run P (ticks a+LayerInit.ticks b.u) s = (law a.d a.m).map final := by
    rw [h.call.resume]
    exact congrArg (PMF.bind (law a.d a.m)) (funext later)
  have during (M) {i : ℕ} (hi : i ≤ LayerInit.ticks b.u) {x : State}
      (hx : x ∈ (run P i (mid M)).support) := layer_prefix high (h.resident M) (paths M) hi hx
  have live (M) := (paths M).returned.live
  refine ⟨h,Flow.exact_run lawEq le_rfl,lawEq,fun M _ hi _ hz => during M hi hz,
    ?_,live,?_,?_,?_⟩
  · intro M
    rw [(paths M).pc,h.call.pc,Nat.add_assoc]
  · intro M
    apply RouteKeysRAM.paid_of_support _ (live M)
    rw [lawEq]
    exact (PMF.mem_support_map_iff ..).mpr ⟨M,law_mem M,rfl⟩
  · have first : Uses P s (ticks a) a.area := by
      obtain ⟨_,_,e,_⟩ := h
      exact e.coins
    refine first.seq (m := 0) ?_
    intro u hu
    rw [h.call.law] at hu
    obtain ⟨M,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hu
    exact Uses.of_steps clean (paths M).trace.steps (h.call.live M) (h.next installed M) (later M)
  · rw [lawEq,PMF.map_comp]
    apply congrArg (PMF.map · (law a.d a.m))
    funext M
    have hz : final M ∈ (run P (LayerInit.ticks b.u) (mid M)).support := by
      rw [later]
      exact (PMF.mem_support_pure_iff ..).mpr rfl
    exact (during M le_rfl hz).joint

theorem middle_placed (high : 257 < a.p) (h : Input a s.mem) (ready : b.Ready a s.mem)
    (live : s.halted = false) (installed : At P s.pc (TapeRAM.image withMiddle s.pc)) :
    ∃ mid final, Linked a b P s mid final ∧
      ∀ M, LayerInit.MiddlePhysical P (mid M) (source a b s.mem M) (final M) := by
  obtain ⟨mid,path⟩ := placed high h live installed.first
  have next (M) : ∃ z, LayerInit.MiddlePhysical P (mid M) (source a b s.mem M) z := by
    obtain ⟨valid,room,args,_⟩ := path.layer ready M
    exact LayerInit.middle_placed valid room args (path.call.live M) (path.next installed M)
  choose final hf using next
  exact ⟨mid,final,compose_layer (t := LayerInit.middle) (c := b.u) (lanes := 2*b.u)
    (post := fun M => LayerInit.MiddleReady (source a b s.mem M) (mid M).mem)
    high path installed LayerInit.middle_clean hf,hf⟩

theorem root_placed {B : ℕ} (high : 257 < a.p) (h : Input a s.mem) (ready : b.Ready a s.mem)
    (quota : s.mem 204 = (B : ℤ)) (live : s.halted = false)
    (installed : At P s.pc (TapeRAM.image withRoot s.pc)) :
    ∃ mid final, Linked a b P s mid final ∧
      ∀ M, LayerInit.RootPhysical P (mid M) (source a b s.mem M) B (final M) := by
  obtain ⟨mid,path⟩ := placed high h live installed.first
  have next (M) : ∃ z, LayerInit.RootPhysical P (mid M) (source a b s.mem M) B z := by
    obtain ⟨valid,_,args,saved⟩ := path.layer ready M
    exact LayerInit.root_placed valid args (saved.trans quota) (path.call.live M)
      (path.next installed M)
  choose final hf using next
  exact ⟨mid,final,compose_layer (t := LayerInit.root) (c := B) (lanes := 4*b.u)
    (post := fun M => LayerInit.RootReady (source a b s.mem M) B (mid M).mem)
    high path installed LayerInit.root_clean hf,hf⟩

end CVPRelease.MatrixDraw
