import ExactCVP.ReleaseMatrixDrawSpec

open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm (Memory State Program run run_add bits addressBits)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber

namespace CVPRelease.MatrixDraw

/-- Two consecutive trees use the same subroutine twice. Nothing resets
the control cell, the scratch bank, or the clock between the two calls. -/
def twice : Text := .seq text text

def Params.later (a : Params) : Params := {a with p := a.next}

/-- An earlier raw matrix after the low descriptors have been reused. -/
def readOld (a : Params) (v : ℕ → ℤ) : a.Matrix :=
  fun i k => Front.bit (decide (v (a.raw+i.val*a.m+k.val) = 1))

variable {a : Params} {P : Program} {s : State} {mid : a.Matrix → State}
    {ret : a.Matrix → a.Matrix → State}

theorem Contract.later (h : Contract a P s mid) (input : Input a s.mem) (M : a.Matrix) :
    Input a.later (mid M).mem := by
  have kept := (h.returned M).2.2.2.2.2.1
  exact ⟨(kept.1 100 (by decide) (by decide)).trans input.dim,
    (kept.1 101 (by decide) (by decide)).trans input.cols,
    (kept.1 102 (by decide) (by decide)).trans input.level,
    (h.drawn.resident M).pointers.free⟩

structure Pair (a : Params) (P : Program) (s : State)
    (mid : a.Matrix → State) (ret : a.Matrix → a.Matrix → State) : Prop where
  high : 257 < a.p
  first : Contract a P s mid
  second : ∀ M, Contract a.later P (mid M) (ret M)

theorem twice_placed (high : 257 < a.p) (input : Input a s.mem) (live : s.halted = false)
    (installed : At P s.pc (TapeRAM.image twice s.pc)) :
    ∃ mid ret, Pair a P s mid ret := by
  obtain ⟨mid,f⟩ := spec high input live installed.first
  have room : 257 < a.later.p := by change 257 < a.next; rw [a.next_eq]; omega
  have each (M : a.Matrix) := spec room (f.later input M)
    (f.drawn.call.live M) (f.drawn.next installed M)
  choose ret g using each
  exact ⟨mid,ret,high,f,g⟩

namespace Pair
variable (h : Pair a P s mid ret)
include h

theorem earlier (M : a.Matrix) {i : ℕ} (hi : i ≤ ticks a) {z : State}
    (hz : z ∈ (run P i (mid M)).support) :
    (∀ q, a.p ≤ q → q < a.next → z.mem q = (mid M).mem q) ∧ readOld a z.mem = M := by
  have high := h.high
  have keep := ((h.second M).frame i hi z hz).2.2.1
  have old := h.first.drawn.resident M
  refine ⟨fun q lo up => keep q (by omega) up,?_⟩
  ext r k
  have hi : r.val*a.m+k.val < a.area := Edge.flat_bound r k
  have top : a.later.p = a.raw+a.area := rfl
  have lo : a.p ≤ a.raw := by unfold Params.raw Params.diag Params.square; omega
  change Front.bit (decide (z.mem (a.raw+r.val*a.m+k.val) = 1)) = _
  rw [keep _ (by omega) (by omega),old.raw]
  exact (show ∀ x : Fin 2, Front.bit (decide ((x.val : ℤ) = 1)) = x from by
    intro x; fin_cases x <;> rfl) (M r k)

theorem physical :
    run P (ticks a+ticks a) s =
      (TapeRAM.independent (law a.d a.m) (law a.d a.m)).map (Function.uncurry ret) := by
  rw [h.first.resume,TapeRAM.independent,PMF.map_bind]
  apply congrArg (PMF.bind (law a.d a.m))
  funext M
  rw [PMF.map_comp]
  exact (h.second M).physical

theorem segment :
    Flow.Segment P s (ticks a+ticks a)
      (TapeRAM.exits (TapeRAM.independent (law a.d a.m) (law a.d a.m))
        (Function.uncurry ret) (ticks a+ticks a)) :=
  Flow.exact_run h.physical le_rfl

theorem joint :
    (run P (ticks a+ticks a) s).map (fun z => (readOld a z.mem,readMatrix a.d a.m z)) =
      TapeRAM.independent (law a.d a.m) (law a.d a.m) := by
  rw [h.physical,PMF.map_comp]
  suffices (fun z : State => (readOld a z.mem,readMatrix a.d a.m z)) ∘ Function.uncurry ret = id by
    rw [this,PMF.map_id]
  funext ⟨M,N⟩
  have hz := (h.second M).drawn.call.physical (law_mem N)
  exact Prod.ext (h.earlier M le_rfl hz).2 ((h.second M).drawn.resident N).read

theorem coins : Uses P s (ticks a+ticks a) (a.area+a.area) := by
  apply h.first.coins.seq
  intro u hu
  rw [h.first.physical] at hu
  obtain ⟨M,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hu
  exact (h.second M).coins

end Pair

end CVPRelease.MatrixDraw
