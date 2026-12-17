import ExactCVP.ReleaseMatrixDrawCoins

open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm (Memory State Program run run_add bits addressBits)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber

namespace CVPRelease.MatrixDraw

variable {a : Params} {P : Program} {s : State} {ret : a.Matrix → State}

/-- Package the physical witnesses behind a matrix-indexed return function. -/
def Drawn (a : Params) (P : Program) (s : State) (ret : a.Matrix → State) : Prop :=
  ∃ w out, Execution a P s w out ∧ ret = finish (a := a) out

theorem placed (high : 257 < a.p) (h : Input a s.mem) (live : s.halted = false)
    (installed : At P s.pc (code s.pc)) : ∃ ret, Drawn a P s ret := by
  obtain ⟨w,out,e⟩ := execute high h live installed
  exact ⟨_,w,out,e,rfl⟩

namespace Drawn
variable (h : Drawn a P s ret)
include h

theorem call : TapeRAM.Call a.window P s (ticks a) 108 (writes a) (law a.d a.m) ret := by
  obtain ⟨_,_,e,rfl⟩ := h
  exact e.matrixCall

theorem result (M : a.Matrix) :
    Resident a M (ret M).mem ∧ SameOutside (writes a) s.mem (ret M).mem ∧
    Kept a s.mem (ret M).mem ∧ (ret M).pc = s.pc+108 ∧ (ret M).halted = false ∧
    (ret M).time ≤ s.time+timeBudget a.n a.j a.p.size s.pc.size := by
  obtain ⟨_,_,e,rfl⟩ := h
  have r := e.returned (encode M)
  exact ⟨e.resident M,r.2.2.2.1,r.2.2.2.2,r.1,r.2.1,e.time _⟩

theorem resident (M : a.Matrix) : Resident a M (ret M).mem := (h.result M).1

theorem segment :
    Flow.Segment P s (ticks a) (TapeRAM.exits (law a.d a.m) ret (ticks a)) :=
  h.call.segment

theorem during {i : ℕ} (hi : i ≤ ticks a) {z : State} (hz : z ∈ (run P i s).support) :
    z.halted = false ∧ SameOutside (writes a) s.mem z.mem ∧ Kept a s.mem z.mem := by
  obtain ⟨_,_,e,rfl⟩ := h
  exact e.during hi hz

/-- Entry to a physically adjacent continuation, for every matrix. -/
theorem next {t : Text} (installed : At P s.pc (TapeRAM.image (.seq text t) s.pc))
    (M : a.Matrix) : At P (ret M).pc (TapeRAM.image t (ret M).pc) := by
  rw [h.call.pc]
  exact installed.second

/-- A continuation may have a different law and duration on each branch. -/
theorem then_segment {β : Type} {B : ℕ} {ν : a.Matrix → PMF (Flow.Exit β)}
    (cont : ∀ M, Flow.Segment P (ret M) B (ν M)) :
    Flow.Segment P s (ticks a+B)
      ((law a.d a.m).bind fun M => (ν M).map (Flow.Exit.after (ticks a))) := by
  have join := h.segment.seq (ν := fun x => ν x.value) (by
    intro x hx
    obtain ⟨M,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
    exact cont M)
  rw [Flow.sequence,TapeRAM.exits,PMF.bind_map] at join
  exact join

end Drawn

/-- Compose before a placed continuation with no representation condition
on its output. The continuation can inspect the full state of this call. -/
theorem linked {t : Text} {β : Type} {B : ℕ} {ν : a.Matrix → State → PMF (Flow.Exit β)}
    (high : 257 < a.p) (input : Input a s.mem) (live : s.halted = false)
    (installed : At P s.pc (TapeRAM.image (.seq text t) s.pc))
    (cont : ∀ M (z : State), Resident a M z.mem → SameOutside (writes a) s.mem z.mem →
      z.halted = false → At P z.pc (TapeRAM.image t z.pc) → Flow.Segment P z B (ν M z)) :
    ∃ ret, Drawn a P s ret ∧ Flow.Segment P s (ticks a+B)
      ((law a.d a.m).bind fun M => (ν M (ret M)).map (Flow.Exit.after (ticks a))) := by
  obtain ⟨ret,h⟩ := placed high input live installed.first
  exact ⟨ret,h,h.then_segment (ν := fun M => ν M (ret M)) fun M =>
    cont M (ret M) (h.resident M) (h.result M).2.1 (h.call.live M) (h.next installed M)⟩

/-- Freshness after an arbitrary earlier segment, whose random exits may
select different bases, placements, and clocks. The full prior exit stays
joint with both the label and the observed arrays. -/
theorem independent {α : Type} {prior : PMF (Flow.Exit α)} {B : ℕ}
    (first : Flow.Segment P s B prior) (d m j : ℕ) (p : Flow.Exit α → ℕ)
    (ready : ∀ x ∈ prior.support, 257 < p x ∧ Input ⟨d,m,j,p x⟩ x.state.mem ∧
      x.state.halted = false ∧ At P x.state.pc (code x.state.pc)) :
    let k := ticks ⟨d,m,j,0⟩
    ∃ f : Flow.Exit α → Maps (15*d) m → State,
      let joint := TapeRAM.fresh prior (law d m) f k
      (∀ x ∈ prior.support, Drawn ⟨d,m,j,p x⟩ P x.state (f x)) ∧
      Flow.Segment P s (B+k) joint ∧
      joint.map Flow.Exit.value = TapeRAM.independent prior (law d m) ∧
      joint.map (fun y => (y.value.1,readMatrix d m y.state)) =
        TapeRAM.independent prior (law d m) ∧
      joint.map (fun y => (y.value.1,readback d m y.state)) =
        TapeRAM.independent prior ((law d m).map (material d m j)) ∧
      ∀ N ≥ B+k, run P N s = prior.bind fun x =>
        (law d m).bind fun M => run P (N-(x.ticks+k)) (f x M) := by
  intro k
  have each (x) (hx : x ∈ prior.support) :=
    placed (ready x hx).1 (ready x hx).2.1 (ready x hx).2.2.1 (ready x hx).2.2.2
  let _ : Nonempty State := ⟨s⟩
  choose! f hf using each
  have seg := TapeRAM.fresh_segment (k := k) (ν := law d m) (finish := f) first
    (fun x hx => (hf x hx).call.law)
  refine ⟨f,hf,seg,TapeRAM.fresh_joint ..,?_,?_,fun _ hn => TapeRAM.fresh_resume seg hn⟩
  · have obs := TapeRAM.fresh_observe (prior := prior) (ν := law d m) (finish := f) k id
      (fun _ => readMatrix d m) (fun x hx M => ((hf x hx).resident M).read)
    rwa [PMF.map_id] at obs
  · rw [TapeRAM.fresh,PMF.map_bind,TapeRAM.independent]
    apply Flow.bind_on
    intro x hx
    rw [PMF.map_comp,PMF.map_comp]
    exact congrArg (PMF.map · (law d m)) (funext fun M =>
      congrArg (Prod.mk x) ((hf x hx).resident M).joint)

end CVPRelease.MatrixDraw
