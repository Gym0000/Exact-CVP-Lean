module

public import CVP.LabelBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Passing a successful pair of lists to the two-list search

For every surviving label, use the two inner witnesses of the specified
minimum. The upper bounds are checked on the entire returned lists.
-/

@[expose] public section
noncomputable section
namespace CVP.Parameters
open ParityMass ParityMass.Discrete MoveGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (K : AddSubgroup E) [DiscreteTopology K]

/-- The portion of the list guarantee needed to transfer the comparison
with a fixed optimum. Cardinality and parity constraints are separate. -/
structure ContainsNear (x : E) (H : ℝ) (U : Finset E) : Prop where
  inside : ∀ k : K, Cell (K:Set E) (3/2) (x+k) →
    ‖x+(k:E)‖^2 ≤ offset K x + H → x+(k:E) ∈ U
  outside : ∀ y ∈ U, ‖y‖^2 ≤ offset K x + H

variable {x : E} {m : K} {H t b : ℝ} {j : Tag K}

theorem usable (hm : ‖x+(m:E)‖^2 = offset K x)
    (hj : j ∈ light K x m (2*H) t b) :
    let a := halfPoint x (representative K j)
    let z := halfPoint (0:E) (representative K j)
    ratio K a t ≤ b ∧ ratio K z t ≤ b ∧
    ∀ U V : Finset E, ContainsNear K a H U → ContainsNear K z H V →
      (∃ u ∈ U, ∃ v ∈ V, u+v = x+m) ∧
      ∀ u ∈ U, ∀ v ∈ V, ‖u‖^2 + ‖v‖^2 ≤ offset K x + 3*H := by
  intro a z
  obtain ⟨ma,mz,u,v,sum,cu,cv,du,dv,d⟩ := light_witness K hm hj
  rw [mul_div_cancel_left₀ H (by norm_num : (2:ℝ) ≠ 0)] at du dv d
  refine ⟨ma,mz,fun U V hU hV => ⟨⟨_,hU.inside u cu du,_,hV.inside v cv dv,sum⟩,?_⟩⟩
  intro y hy w hw
  change offset K a + offset K z ≤ offset K x + H at d
  linarith only [hU.outside y hy,hV.outside w hw,d]

/-- Searching a whole rectangle may return a different representation
or a point outside U+V. Membership in the original translate suffices. -/
theorem search_exact (hm : ‖x+(m:E)‖^2 = offset K x)
    (hj : j ∈ light K x m (2*H) t b) {U V : Finset E}
    (hU : ContainsNear K (halfPoint x (representative K j)) H U)
    (hV : ContainsNear K (halfPoint 0 (representative K j)) H V)
    (r : K) (best : ∀ u ∈ U, ∀ v ∈ V, ‖x+(r:E)‖ ≤ ‖u+v‖) :
    ‖x+(r:E)‖^2 = offset K x := by
  obtain ⟨u,hu,v,hv,sum⟩ := ((usable K hm hj).2.2 U V hU hV).1
  have h := best u hu v hv
  rw [sum] at h
  exact le_antisymm ((pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq hm) (offset_le K x r)

theorem list_cap {c : Schedule} {n : ℕ} (h : Large c n) {a : ℕ}
    (ha : a ≤ 2^(table n+18*hot c n)) : a ≤ 2^limit n :=
  ha.trans (Nat.pow_le_pow_right (by decide) h.length_cap)

end CVP.Parameters
