import ExactCVP.ReleaseActualTagsBasis

/-!
# Moving the origin within a lattice coset

The points in the finset stay fixed. The inside condition is reindexed by addition
on the subgroup, and the outside condition uses invariance of the squared minimum.
-/

noncomputable section
namespace CVPRelease.ActualTags

open Spec CVP.ListCard CVP.FixedMoves CVP.ParityMass CVP.ParityMass.Discrete
open CVP.Parameters CVP.Sumset

section Translation

variable {E : Type*} [NormedAddCommGroup E] (K : AddSubgroup E) (x : E) (k : K)

/-- Reindex the relative mass by a bijection of the summation domain.
No convergence assumption or restriction on the width is necessary. -/
theorem ratio_add (s : ℝ) : ratio K (x + k) s = ratio K x s := by
  rw [ratio, offset_add, ratio, normalized, normalized]
  have eq : relative K (x + k) (offset K x) s = relative K x (offset K x) s := by
    let f := fun u : K => energy (offset K x) s (x + u)
    have h : (fun u : K => energy (offset K x) s (x + k + u)) = f ∘ Equiv.addLeft k := by
      funext u
      simp [f, add_assoc]
    rw [relative, relative, h]
    exact (Equiv.addLeft k).tsum_eq f
  rw [eq]

theorem parityTable_add_iff (U : Finset E) :
    ParityTable K (x + k) U ↔ ParityTable K x U := by
  constructor
  · intro h
    refine ⟨fun y hy => ?_, h.separated⟩
    rw [show y - x = y - (x + k) + k by abel]
    exact K.add_mem (h.translated y hy) k.property
  · intro h
    refine ⟨fun y hy => ?_, h.separated⟩
    rw [← sub_sub]
    exact K.sub_mem (h.translated y hy) k.property

variable [InnerProductSpace ℝ E]

theorem containsNear_add_iff (H : ℝ) (U : Finset E) :
    ContainsNear K (x + k) H U ↔ ContainsNear K x H U := by
  have move (y : E) (a : K) (h : ContainsNear K y H U) : ContainsNear K (y + a) H U := by
    constructor
    · intro b cell short
      have eq : y + (a : E) + b = y + ((a + b : K) : E) := by
        rw [AddSubgroup.coe_add, add_assoc]
      rw [offset_add] at short
      rw [eq] at cell short ⊢
      exact h.inside (a + b) cell short
    · rw [offset_add]
      exact h.outside
  refine ⟨fun h => ?_, move x k⟩
  simpa only [AddSubgroup.coe_neg, add_neg_cancel_right] using move (x + k) (-k) h

/-- Equal minima and ratios, with both table specifications preserved in both directions. -/
structure Transport (y : E) : Prop where
  minimum : offset K x = offset K y
  mass : ∀ s, ratio K x s = ratio K y s
  parity : ∀ U, ParityTable K x U ↔ ParityTable K y U
  near : ∀ H U, ContainsNear K x H U ↔ ContainsNear K y H U

theorem transport_add : Transport K (x + k) x :=
  ⟨offset_add x k, ratio_add K x k, parityTable_add_iff K x k, containsNear_add_iff K x k⟩

/-- Doubling a lattice vector before taking the half-shift moves the origin
by the original lattice vector, even when the chosen representative changes. -/
theorem transport_even (i : K) :
    Transport K (halfPoint x ((i + (2 : ℕ) • k : K) : E)) (halfPoint x i) := by
  rw [half_add_two]
  exact transport_add K _ k

end Translation

variable {p n : ℕ} (B : Basis p n) (t : Fin p → ℚ) (w : Fin n → Bool)

/-- The same carry works for all targets, in particular for t and zero. -/
theorem shifted_translate :
    origin (Twice.shifted B t (bitLift w)) =
      halfPoint (origin t) (representative (groupOf B) (toTag B w)) + carry B w := by
  rw [origin_shifted]
  change halfPoint (origin t) (inputRep B w) = _
  rw [input_decomposition, half_add_two]

theorem shifted_transport :
    Transport (groupOf B) (origin (Twice.shifted B t (bitLift w)))
      (halfPoint (origin t) (representative (groupOf B) (toTag B w))) := by
  rw [shifted_translate]
  exact transport_add _ _ _

theorem zero_transport :
    Transport (groupOf B) (origin (Twice.shifted B 0 (bitLift w)))
      (halfPoint 0 (representative (groupOf B) (toTag B w))) := by
  simpa only [origin_zero] using shifted_transport B 0 w

#print axioms ratio_add
#print axioms parityTable_add_iff
#print axioms containsNear_add_iff
#print axioms transport_add
#print axioms transport_even
#print axioms shifted_translate
#print axioms shifted_transport
#print axioms zero_transport

end CVPRelease.ActualTags
