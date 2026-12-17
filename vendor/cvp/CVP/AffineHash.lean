module

public import CVP.PairwiseHit
public import CVP.BinaryAverage
import Mathlib.Tactic.NormNum

/-! # Affine binary hashing with a shared random offset

The offset supplies uniform marginals even for the zero label. Joint
hits reduce exactly to a collision of the underlying random linear map.
-/

@[expose] public section

open Finset

namespace CVP.AffineHash

variable {Ω I Y : Type*} [Fintype Ω] [Fintype Y]
  [DecidableEq Y]

def hit (f : Ω → I → Y) (z : Ω × Y) (i : I) : Bool :=
  decide (f z.1 i = z.2)

theorem single (f : Ω → I → Y) (i : I) :
    (univ.filter (fun z : Ω × Y => f z.1 i = z.2)).card *
      Fintype.card Y = Fintype.card (Ω × Y) := by
  have hc :
      (univ.filter (fun z : Ω × Y => f z.1 i = z.2)).card =
        Fintype.card Ω := by
    rw [← Finset.card_univ]
    symm
    refine Finset.card_bij (fun w _ => (w, f w i)) ?_ ?_ ?_
    · intro w _
      simp
    · intro a _ b _ hab
      exact congrArg Prod.fst hab
    · rintro ⟨w, y⟩ hw
      exact ⟨w, mem_univ _, Prod.ext rfl (mem_filter.mp hw).2⟩
  rw [hc, Fintype.card_prod]

theorem pair (f : Ω → I → Y)
    (h : ∀ i j : I, i ≠ j →
      (univ.filter (fun w : Ω => f w i = f w j)).card *
        Fintype.card Y = Fintype.card Ω)
    (i j : I) (hij : i ≠ j) :
    (univ.filter (fun z : Ω × Y =>
      f z.1 i = z.2 ∧ f z.1 j = z.2)).card *
        (Fintype.card Y) ^ 2 = Fintype.card (Ω × Y) := by
  have hc :
      (univ.filter (fun z : Ω × Y =>
        f z.1 i = z.2 ∧ f z.1 j = z.2)).card =
      (univ.filter (fun w : Ω => f w i = f w j)).card := by
    symm
    refine Finset.card_bij (fun w _ => (w, f w i)) ?_ ?_ ?_
    · intro w hw
      exact mem_filter.mpr
        ⟨mem_univ _, rfl, (mem_filter.mp hw).2.symm⟩
    · intro a _ b _ hab
      exact congrArg Prod.fst hab
    · rintro ⟨w, y⟩ hw
      obtain ⟨_, hi, hj⟩ := mem_filter.mp hw
      exact ⟨w, mem_filter.mpr ⟨mem_univ _, hi.trans hj.symm⟩,
        Prod.ext rfl hi⟩
  rw [hc, Fintype.card_prod, pow_two, ← Nat.mul_assoc, h i j hij]

theorem single_bool (f : Ω → I → Y) (i : I) :
    (univ.filter (fun z : Ω × Y => hit f z i = true)).card *
      Fintype.card Y = Fintype.card (Ω × Y) := by
  simpa [hit] using single f i

theorem pair_bool (f : Ω → I → Y)
    (h : ∀ i j : I, i ≠ j →
      (univ.filter (fun w : Ω => f w i = f w j)).card *
        Fintype.card Y = Fintype.card Ω)
    (i j : I) (hij : i ≠ j) :
    (univ.filter (fun z : Ω × Y =>
      hit f z i = true ∧ hit f z j = true)).card *
        (Fintype.card Y) ^ 2 = Fintype.card (Ω × Y) := by
  simpa [hit] using pair f h i j hij


open CVP.BinaryFiber
open scoped Classical

/-- Half the matrix-offset pairs select some label from any prescribed
injective family with at least as many labels as output words. -/
theorem many [Fintype I] {r n : ℕ} (labels : I → Fin n → Bit)
    (distinct : Function.Injective labels) (size : 2^r ≤ Fintype.card I) :
    Fintype.card (Maps r n × (Fin r → Bit)) ≤
      2 * (univ.filter (fun z : Maps r n × (Fin r → Bit) =>
        ∃ i, z.1.mulVec (labels i) = z.2)).card := by
  let f : Maps r n → I → (Fin r → Bit) := fun A i => A.mulVec (labels i)
  have hc : Fintype.card (Fin r → Bit) = 2^r := by simp [Bit, ZMod.card]
  have eq (i j : I) (h : i ≠ j) :
      (univ.filter (fun A => f A i = f A j)).card * Fintype.card (Fin r → Bit) =
        Fintype.card (Maps r n) := by
    rw [hc]
    exact collision_count (labels i) (labels j) (distinct.ne h)
  have count := half_of_pairwise (hit f) _ Fintype.card_pos (hc.trans_le size)
    (single_bool f) (fun i j h => (pair_bool f eq i j h).le)
  simpa only [hit, decide_eq_true_eq, f] using count

end CVP.AffineHash
