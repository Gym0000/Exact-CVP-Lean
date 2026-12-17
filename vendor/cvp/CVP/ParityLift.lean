module

public import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Abel

/-! # Removing a binary digit in a finite-index additive quotient -/

@[expose] public section
namespace CVP.ParityLift

variable {G : Type*} [AddCommGroup G]

def twice (G : Type*) [AddCommGroup G] : G →+ G where
  toFun x := x + x
  map_zero' := by simp
  map_add' x y := by abel

/-- Saturate A only modulo the doubled ambient group. -/
def parity (A : AddSubgroup G) := A ⊔ (twice G).range
def half (A : AddSubgroup G) := A.comap (twice G)

variable (A : AddSubgroup G)

theorem mem_half (x : G) : x ∈ half A ↔ x+x ∈ A := Iff.rfl

theorem mem_parity (x : G) :
    x ∈ parity A ↔ ∃ a : A, ∃ y : G, x = (a:G)+(y+y) := by
  rw [parity, AddSubgroup.mem_sup]
  constructor
  · rintro ⟨a, ha, _, ⟨y, rfl⟩, rfl⟩
    exact ⟨⟨a,ha⟩,y,rfl⟩
  · rintro ⟨a,y,rfl⟩
    exact ⟨a,a.property,_,⟨y,rfl⟩,rfl⟩

theorem le_half : A ≤ half A := fun _ hx => A.add_mem hx hx

theorem parity_mono : parity A ≤ parity (half A) :=
  sup_le_sup_right (le_half A) _

theorem descent (r : ℕ) (h : ∀ x : G, (2^(r+1) : ℕ) • x ∈ A) :
    ∀ x : G, (2^r : ℕ) • x ∈ half A := by
  intro x
  rw [mem_half, ← two_nsmul, ← mul_smul, ← pow_succ']
  exact h x

/-- Both index factors are intrinsic. Mathlib's zero convention for
infinite index also makes this equality valid without finiteness. -/
theorem index_identity :
    A.index = (parity A).index * (half A).index := by
  have le : A ≤ parity A := le_sup_left
  rw [← AddSubgroup.relIndex_mul_index le, mul_comm, half, AddSubgroup.index_comap,
    parity, AddSubgroup.relIndex_sup_left]

end CVP.ParityLift
