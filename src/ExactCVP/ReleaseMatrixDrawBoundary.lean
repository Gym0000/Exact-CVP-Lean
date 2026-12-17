import ExactCVP.ReleaseMatrixDrawTests

open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm (Memory State Program run run_add bits addressBits)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber

namespace CVPRelease.MatrixDraw

namespace Tests

/-- The check uses symbolic placement. No execution or allocation on the
host is needed even when both the code and data addresses are enormous. -/
theorem wide (p pc : ℕ) (h : 257 < p) : Check ⟨1,0,301,p⟩ pc ∧
    ticks ⟨1,0,301,p⟩ = 2019 := by
  refine ⟨check _ _ h,?_⟩
  rw [ticks_eq]
  norm_num [Params.cells,Params.area,Params.n,Params.rows]

/-- Even the all-zero matrix is an ordinary atom of the draw. -/
theorem zeroMatrix :
    ∃ z ∈ (run (caller text 9) (ticks first) (start first 9)).support,
      Resident first (fun _ _ => Front.bit false) z.mem ∧
      z.mem 300 = 1 ∧ z.mem 330 = 0 ∧ z.mem 587 = 0 ∧ z.mem 602 = -987654321 := by
  obtain ⟨z,hz,_,r,tail⟩ := atom (check first 9 (by decide)) (fun _ _ => Front.bit false)
  have h := r.tags ⟨0,by decide⟩
  have t := r.matrix ⟨0,by decide⟩ ⟨15,by decide⟩
  have raw := r.raw ⟨0,by decide⟩ ⟨0,by decide⟩
  exact ⟨z,hz,r,h.trans (by decide),t.trans (by decide),raw.trans (by decide),tail⟩

def batch : Batch := ⟨0,300,300,1⟩

noncomputable def layerMem : Memory :=
  (((((dirty first).update 103 0).update 104 300).update 106 300).update 114 1).update 204 0

noncomputable def layerStart : State := ⟨11,layerMem,false,37,0⟩

theorem layer_input : Input first layerStart.mem := by
  have h := input first
  constructor <;> simp [layerStart,layerMem,Finsupp.update_apply,h.dim,h.cols,h.level,h.free]

theorem layer_ready : batch.Ready first layerStart.mem := by
  constructor
  · simp [layerStart,layerMem,Finsupp.update_apply,batch]
  · simp [layerStart,layerMem,Finsupp.update_apply,batch]
  · simp [layerStart,layerMem,Finsupp.update_apply,batch]
  · simp [layerStart,layerMem,Finsupp.update_apply,batch]
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro i hi
    exact False.elim (Nat.not_lt_zero i hi)

theorem rootZero :
    ∃ w z, Linked first batch (caller withRoot 11) layerStart w z ∧
      ∀ M, LayerInit.RootPhysical (caller withRoot 11) (w M) (source first batch layerMem M) 0 (z M) :=
  root_placed (by decide) layer_input layer_ready (by simp [layerStart,layerMem]) rfl
    (installed withRoot 11)

theorem middleEmpty :
    ∃ w z, Linked first batch (caller withMiddle 11) layerStart w z ∧
      ∀ M, LayerInit.MiddlePhysical (caller withMiddle 11) (w M) (source first batch layerMem M) (z M) :=
  middle_placed (by decide) layer_input layer_ready rfl (installed withMiddle 11)

end Tests

end CVPRelease.MatrixDraw
