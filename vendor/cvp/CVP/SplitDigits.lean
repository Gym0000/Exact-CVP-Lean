module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Tactic.Choose

/-! # Surjectivity and kernel of the two-block parity map -/

@[expose] public section
namespace CVP.BinaryFiber

variable {G I J : Type*} [AddCommGroup G]

def splitDigits (e : G ≃+ ((I ⊕ J) → ℤ)) :
    G →+ ((I → ZMod 2) × (J → ZMod 2)) where
  toFun g := (fun i => (e g (Sum.inl i) : ZMod 2),
              fun j => (e g (Sum.inr j) : ZMod 2))
  map_zero' := by
    apply Prod.ext <;> funext x <;> simp
  map_add' g h := by
    apply Prod.ext <;> funext x <;> simp

theorem onto (e : G ≃+ ((I ⊕ J) → ℤ)) :
    Function.Surjective (splitDigits e) := by
  rintro ⟨a, b⟩
  let f : (I ⊕ J) → ℤ :=
    Sum.elim (fun i => ((a i).val : ℤ))
             (fun j => ((b j).val : ℤ))
  refine ⟨e.symm f, ?_⟩
  apply Prod.ext
  · funext i
    change (e (e.symm f) (Sum.inl i) : ZMod 2) = a i
    rw [e.apply_symm_apply]
    simp [f]
  · funext j
    change (e (e.symm f) (Sum.inr j) : ZMod 2) = b j
    rw [e.apply_symm_apply]
    simp [f]

theorem zero_iff (e : G ≃+ ((I ⊕ J) → ℤ)) (g : G) :
    splitDigits e g = 0 ↔ ∃ h : G, g = h + h := by
  have cast_zero (z : ℤ) :
      (z : ZMod 2) = 0 ↔ (2 : ℤ) ∣ z := by
    simp only [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_ofNat]
  constructor
  · intro hg
    have hdiv : ∀ k : I ⊕ J, (2 : ℤ) ∣ e g k := by
      intro k
      apply (cast_zero _).mp
      cases k with
      | inl i =>
        exact congrFun (congrArg Prod.fst hg) i
      | inr j =>
        exact congrFun (congrArg Prod.snd hg) j
    choose f hf using hdiv
    refine ⟨e.symm f, ?_⟩
    apply e.injective
    rw [map_add, e.apply_symm_apply]
    funext k
    rw [Pi.add_apply, hf k, two_mul]
  · rintro ⟨h, rfl⟩
    have hz (k : I ⊕ J) : (e (h + h) k : ZMod 2) = 0 := by
      apply (cast_zero _).mpr
      refine ⟨e h k, ?_⟩
      rw [map_add, Pi.add_apply, two_mul]
    apply Prod.ext
    · funext i
      exact hz (Sum.inl i)
    · funext j
      exact hz (Sum.inr j)

end CVP.BinaryFiber
