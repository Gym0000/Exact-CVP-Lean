module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Abel

@[expose] public section

namespace CVP.MidpointFiber

variable {G : Type*} [AddCommGroup G]

def pairEquiv (U V : AddSubgroup G)
    (twice : ∀ x ∈ U, x + x ∈ V)
    (u : G) (hu : u ∈ U) :
    {f : G // u + f ∈ V} ≃
    {p : G × G // p.1 ∈ V ∧ p.2 ∈ V ∧ p.1 + p.2 = u + u} where
  toFun f := by
    refine ⟨(u + f.val, u - f.val), f.property, ?_, ?_⟩
    · change u - f.val ∈ V
      rw [show u - f.val = (u + u) - (u + f.val) by abel]
      exact V.sub_mem (twice u hu) f.property
    · change (u + f.val) + (u - f.val) = u + u
      abel
  invFun p := by
    refine ⟨p.val.1 - u, ?_⟩
    rw [show u + (p.val.1 - u) = p.val.1 by abel]
    exact p.property.1
  left_inv f := by
    apply Subtype.ext
    change (u + f.val) - u = f.val
    abel
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · change u + (p.val.1 - u) = p.val.1
      abel
    · change u - (p.val.1 - u) = p.val.2
      calc
        u - (p.val.1 - u) = (u + u) - p.val.1 := by abel
        _ = (p.val.1 + p.val.2) - p.val.1 := by
          rw [p.property.2.2]
        _ = p.val.2 := by abel

theorem tsum_pair (U V : AddSubgroup G)
    (twice : ∀ x ∈ U, x + x ∈ V)
    (u : G) (hu : u ∈ U) (g : G → ℝ) :
    (∑' f : {f : G // u + f ∈ V},
      g (u + f.val) * g (u - f.val)) =
    (∑' p : {p : G × G //
        p.1 ∈ V ∧ p.2 ∈ V ∧ p.1 + p.2 = u + u},
      g p.val.1 * g p.val.2) := by
  exact (pairEquiv U V twice u hu).tsum_eq
    (fun p => g p.val.1 * g p.val.2)

theorem diff_mem_twice (U V : AddSubgroup G)
    (sub : V ≤ U) (u : G) (hu : u ∈ U)
    (a b : G) (ha : a ∈ V) (_hb : b ∈ V)
    (hsum : a + b = u + u) :
    ∃ z ∈ U, a - b = z + z := by
  refine ⟨a - u, U.sub_mem (sub ha) hu, ?_⟩
  calc
    a - b = (a + a) - (a + b) := by abel
    _ = (a + a) - (u + u) := by rw [hsum]
    _ = (a - u) + (a - u) := by abel

end CVP.MidpointFiber
