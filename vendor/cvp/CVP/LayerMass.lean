module

public import CVP.MidpointFiber
public import CVP.CircleKeys
public import CVP.ParityMass
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # Exact midpoint mass for the prescribed successor sublattice -/

public section
namespace CVP.MidpointFiber
open RankGap ParityMass

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The fiber over the output u is parametrized by the actual child
lattice translated by -u. The distance offset D belongs to the whole
coset and is the same at each level. -/
theorem energy_sum (U V : AddSubgroup E) (twice : ∀ x ∈ U, x + x ∈ V)
    {u : E} (hu : u ∈ U) (t : E) (s D c : ℝ) :
    (∑' p : {p : E × E // p.1 ∈ V ∧ p.2 ∈ V ∧ p.1 + p.2 = u + u},
      (c * energy D (Real.sqrt 2 * s) (p.val.1-t)) *
      (c * energy D (Real.sqrt 2 * s) (p.val.2-t))) =
    c^2 * energy D s (u-t) * shifted V s (-u) := by
  let g := fun x => c * energy D (Real.sqrt 2 * s) (x-t)
  rw [← tsum_pair U V twice u hu g]
  let e : V ≃ {f : E // u + f ∈ V} :=
    ⟨fun x => ⟨-u+x, by simp⟩,
      fun f => ⟨u+f.val,f.property⟩,
      fun x => Subtype.ext (by simp),fun f => Subtype.ext (by simp)⟩
  rw [← e.tsum_eq,shifted,← tsum_mul_left]
  refine tsum_congr fun i => ?_
  let f := -u + (i:E)
  change g (u+f) * g (u-f) = c^2 * energy D s (u-t) * weight s f
  unfold g
  rw [show u+f-t = u-t+f by abel,show u-f-t = u-t-f by abel,
    mul_mul_mul_comm,ParityMass.parallelogram]
  ring

open BinaryFiber CircleKeys
theorem chain_energy {d m : ℕ} (L : AddSubgroup E)
    (e : L ≃+ ((Fin (15*d) ⊕ Fin m) → ℤ)) (M : Maps (15*d) m) (j : ℕ)
    (u : L) (hu : u ∈ level e M j) (t : E) (s D c : ℝ) :
    let V := (level e M (j+1)).map L.subtype
    (∑' p : {p : E × E // p.1 ∈ V ∧ p.2 ∈ V ∧ p.1 + p.2 = (u:E) + u},
      (c * energy D (Real.sqrt 2 * s) (p.val.1-t)) *
      (c * energy D (Real.sqrt 2 * s) (p.val.2-t))) =
    c^2 * energy D s ((u:E)-t) * shifted V s (-(u:E)) := by
  intro V
  refine energy_sum ((level e M j).map L.subtype) V ?_ ⟨u,hu,rfl⟩ t s D c
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x+x,twice_mem_next e M j hx,rfl⟩

end CVP.MidpointFiber
