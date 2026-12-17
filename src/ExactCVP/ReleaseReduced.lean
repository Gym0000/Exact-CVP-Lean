import ExactCVP.ReleaseFlagGate

/-! # Both branches can return in reduced coordinates and share one transport -/
namespace CVPRelease.Reduced
open Spec (Basis Coeff)
open CVPBase (LLLState)
open LinftySVP.Algorithm (Program)
open CVP.Parameters (Schedule Cost)
open Services (after oneSVP oneZWT)
open InputBounds (W)
open MixedRadix (wireWidth)
open ResultBits (digits base)

variable {m n L : ℕ} {A : Basis m n} {t : Fin m → ℚ} {s : LLLState m n}
    {c : Schedule} {S Z : Program} {U : Cost} {T : ℕ → ℕ}

def small (A : Basis m n) (t : Fin m → ℚ) : Coeff n :=
  if Tiny.checked (Tiny.table A) then MixedRadix.best A t (Tiny.table A) else fun _ => 0

theorem small_eq (s : LLLState m n) (t : Fin m → ℚ) :
    (Tiny.Request.mk s.basis t s.change).eval.getD (fun _ => 0) =
      Tiny.push s.change (small s.basis t) := by
  rw [← MixedRadix.evaluate_eq]
  unfold small MixedRadix.evaluate
  dsimp only
  split
  · rfl
  · rw [Tiny.push_eq]
    exact (Matrix.mulVec_zero s.change).symm

noncomputable def law (A : Basis m n) (t : Fin m → ℚ) (c : Schedule)
    (S Z : Program) (U : Cost) (T : ℕ → ℕ) :=
  if Regime.main c n then Prepared.law A t c S Z U T
  else PMF.pure (small A t)

/-- This equality is unconditional, including a failed adjacency check. -/
theorem transport (s : LLLState m n) (t : Fin m → ℚ) :
    after RecPlan.fair (oneSVP S U) (oneZWT Z T) c t s =
      (law s.basis t c S Z U T).map (Tiny.push s.change) := by
  by_cases h : Regime.main c n = true
  · rw [law,ite_eq_left h,Services.main_eq t s h]
  · rw [law,ite_eq_right h,Services.after,ite_eq_right h,PMF.pure_map,small_eq]
    rfl

theorem short (h : InputBounds.Bounds A t S U s L) :
    Edge.Fits (digits L) (small s.basis t) := by
  have hm := h.original.rows
  have hn := h.original.cols
  have data := MixedRadix.bounds h.output.represents.independent
    (hm.trans (InputBounds.length_le_W L)) h.state.basis h.targets.direct.fields h.state.changeSize
  have le : wireWidth n (W L) ≤ wireWidth L (W L) := by
    unfold wireWidth; simp only [Nat.pow_eq]; gcongr
  have frame := (MixedRadix.width_components m n (W L) (W L)).2.2.2.1
  intro i
  unfold small
  split
  · exact (data.winnerWidth.1 i).trans ((Nat.le_succ _).trans
      (frame.trans (data.common.trans (le.trans (Nat.le_add_left ..)))))
  · exact Nat.zero_le _

theorem widths (h : InputBounds.Bounds A t S U s L)
    {z} (hz : z ∈ (law s.basis t c S Z U T).support) :
    Edge.FitsTable (digits L) s.change ∧ Edge.Fits (digits L) z := by
  refine ⟨fun i j => (h.state.changeSize i j).trans (by unfold digits; omega),?_⟩
  unfold law at hz
  split at hz
  · next main =>
    have bound := ChoiceBounds.prepared (Regime.runs_iff.mp main)
      (ResultBits.scalar_inputs h) Z S U T z hz
    exact fun i => (bound i).trans ((ResultBits.walk_width h).trans (by unfold digits; omega))
  · obtain rfl := (PMF.mem_support_pure_iff ..).mp hz
    exact short h

theorem all (full : LinearIndependent ℚ A.col) {x : Greedy.Tapes n}
    (hist : x ∈ (Greedy.history A (Driver.rounds n) S U n).support)
    {z} (hz : z ∈ (law (Greedy.replay A x n).basis t c S Z U T).support) :
    let L := (Spec.cvpBits A t).length
    Edge.FitsTable (digits L) (Greedy.replay A x n).change ∧ Edge.Fits (digits L) z :=
  widths (InputBounds.of_support full t ((Greedy.mem_law_iff ..).mpr ⟨x,hist,rfl⟩)) hz

#print axioms small
#print axioms transport
#print axioms all
end CVPRelease.Reduced
