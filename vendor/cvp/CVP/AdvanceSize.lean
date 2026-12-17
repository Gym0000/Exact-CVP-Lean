module

public import CVP.Correction
import Mathlib.Tactic.Ring

public section
namespace CVP.FixedMoves
open LinftySVP.Algorithm


theorem bounded_iteration_bit_growth
    {ι : Type*}
    (a v : ℕ → ι → ℤ)
    (ha : ∀ j i, a (j + 1) i = a j i - 2 * v j i)
    (b : ℕ)
    (h₀ : ∀ i, (a 0 i).natAbs.size ≤ b)
    (hv : ∀ j i, (v j i).natAbs.size ≤ b) :
    ∀ j i, (a j i).natAbs < (2 * j + 1) * 2 ^ b ∧
      (a j i).natAbs.size ≤ b + (2 * j + 1).size := by
  have hbound : ∀ j i, (a j i).natAbs < (2 * j + 1) * 2 ^ b := by
    intro j
    induction j with
    | zero =>
      intro i
      simpa using (Nat.size_le.mp (h₀ i))
    | succ j ih =>
      intro i
      have hv' : (v j i).natAbs < 2 ^ b :=
        Nat.size_le.mp (hv j i)
      rw [ha j i, sub_eq_add_neg]
      calc
        _ ≤ (a j i).natAbs + (-(2 * v j i)).natAbs :=
          Int.natAbs_add_le _ _
        _ = (a j i).natAbs + 2 * (v j i).natAbs := by
          rw [Int.natAbs_neg, Int.natAbs_mul]
          rfl
        _ < (2 * j + 1) * 2 ^ b + 2 * 2 ^ b :=
          Nat.add_lt_add (ih i)
            (Nat.mul_lt_mul_of_pos_left hv' (by decide))
        _ = (2 * (j + 1) + 1) * 2 ^ b := by ring
  intro j i
  refine ⟨hbound j i, Nat.size_le.mpr ?_⟩
  have hsize : 2 * j + 1 < 2 ^ (2 * j + 1).size :=
    Nat.size_le.mp le_rfl
  rw [pow_add, mul_comm (2 ^ b)]
  exact lt_of_lt_of_le (hbound j i)
    (Nat.mul_le_mul_right (2 ^ b) hsize.le)

/-- Every chosen step is read from the same original table. Bounding
the path by its total displacement gives logarithmic overhead in j. -/
theorem walk_bits {m n b : ℕ} (B : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ)
    (c : Fin n → ℤ) (us : List (Fin n → ℤ))
    (hc : ∀ i, bits (c i) ≤ b) (hu : ∀ u ∈ 0 :: us, ∀ i, bits (u i) ≤ b)
    (j : ℕ) (i : Fin n) :
    bits (walk B t us c j i) ≤ b + (2*j+1).size := by
  let v := fun j => chosen B t us (walk B t us c j)
  have hv (k i) : bits (v k i) ≤ b := hu _ (List.mem_iff_getElem?.mpr
    ⟨_,(chosen_spec B t us (walk B t us c k)).found⟩) i
  exact (bounded_iteration_bit_growth (walk B t us c) v
    (fun k _ => by rw [walk_succ]; rfl) b hc hv j i).2

end CVP.FixedMoves
