import ExactCVP.ReleaseBatchPickAdapter
import ExactCVP.ReleaseBatchChargeLoop

/-! # Preserving the selector's live inputs across every stochastic exit -/
namespace CVPRelease.BatchPick
open LinftySVP.Algorithm (Program State Memory)
open CVPRelease.Flow (Exit)
open BatchCharge
open Spec (Basis svpBits)
open SVPBoost (Tape Reply)

variable {H S : Program} {f p out d base n m k T site j : ℕ} {bs : List Bool}
    {s : State} {Q : Basis m n} {y : Exit (Reply n)} {z : Exit (Tape n)}
    {μ : PMF (Exit (Tape n))}

def Kept (i : ℕ) : Prop :=
  (16 ≤ i ∧ i < 20) ∨ (24 ≤ i ∧ i < 125) ∨ (127 ≤ i ∧ i < 217) ∨
    i = 218 ∨ i = 219 ∨ (240 ≤ i ∧ i < 256)

theorem one (it : Iteration H S site f p out d n T bs j base s y)
    {i : ℕ} (reg : Kept i) : y.state.mem i = s.mem i := by
  obtain ⟨_,call,e,he,u,v,_,_,saved,_,jump⟩ := it.trace
  have low := saved.ready.aboveControl
  have cap := saved.ready.fits
  have above := saved.ready.above
  have sep := saved.ready.sep
  have high := saved.store.layout.high
  unfold Kept at reg
  exact (jump.frame _ (by simp)).trans ((saved.store.frame _ (by rw [ShotStore.mem_writes]; omega)).trans
    ((saved.reload.frame _ (by simp; omega)).trans ((call.valid e he).frame i
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))))

theorem loop (trace : Loop H S site f p out d n T bs base s z)
    {i : ℕ} (reg : Kept i) : z.state.mem i = s.mem i := by
  induction trace with
  | nil => rfl
  | cons it _ ih => exact ih.trans (one it reg)

theorem frame (ex : Execution H S f p out d base T k s Q μ) (hz : z ∈ μ.support)
    {i : ℕ} (reg : Kept i) : z.state.mem i = s.mem i := by
  obtain ⟨t,y,save,trace,rfl⟩ := ex.visits _ hz
  exact (loop trace reg).trans (save.frame _ (by simp; unfold Kept at reg; omega))

#print axioms frame
end CVPRelease.BatchPick
