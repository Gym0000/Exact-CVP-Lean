import ExactCVP.ReleaseGridFinite
import Mathlib.Data.Nat.Size

/-!
# Exact rational decoding and size of the grid entries

The encoded widths and their squares use natural numbers only. The
bounds here are for the unreduced integers, so they do not rely on a
cancellation or a rational reduction routine.
-/

namespace CVPRelease.Grid

variable {n H u v i : ℕ} {p q : Width}

/-- Bit budget for either integer in an unreduced width. -/
def storedBits (n H : ℕ) : ℕ := H + 1 + (2*n + 1) * steps n H

/-- The squared widths, stored in the same order as the original widths. -/
def squares (G : List Width) : List Width := G.map square

theorem squares_length (G : List Width) : (squares G).length = G.length := List.length_map square

/-- Exact equality in the rational field, including the endpoint at index zero. -/
theorem width_rat (p : Width) (n i : ℕ) :
    ((width p n i).1:ℚ) / (width p n i).2 =
      ((p.1:ℚ) / p.2) * (1 + 1 / (2 * (n:ℚ))) ^ i := by
  apply Rat.cast_injective (α := ℝ)
  push_cast
  exact (width_value p n i).trans (by rw [scale, factor_value]; rfl)

/-- In particular the list contains no duplicate real widths when its rank is positive. -/
theorem grid_strict (hn : 0 < n) (hp : 0 < value p) (H : ℕ) :
    (grid p n H).Pairwise (fun x y => value x < value y) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  rw [grid_length] at hi hj
  rw [grid_get p (Nat.le_of_lt_succ hi), grid_get p (Nat.le_of_lt_succ hj),
    width_value, width_value]
  exact scale_strictMono hn hp hij

theorem grid_valid (hp : 0 < value p) (hq : q ∈ grid p n H) :
    0 < q.1 ∧ 0 < q.2 ∧ 0 < value q := by
  obtain ⟨i, _, rfl⟩ := mem_grid.mp hq
  have pos := (width_value p n i).symm ▸ scale_pos hp n i
  refine ⟨Nat.pos_of_ne_zero ?_, Nat.pos_of_ne_zero ?_, pos⟩
  · intro h
    simp [value, h] at pos
  · intro h
    simp [value, h] at pos

/-- All numerator and denominator bits are paid for, including position zero. -/
theorem grid_bits (hu : u+n ≤ H) (hq : q ∈ grid (seed n u) n H) :
    q.1.size ≤ storedBits n H ∧ q.2.size ≤ storedBits n H := by
  obtain ⟨i, hi, rfl⟩ := mem_grid.mp hq
  have fac : (factor n).1 ≤ 2^(2*n+1) ∧ (factor n).2 ≤ 2^(2*n+1) := by
    have h := Nat.lt_two_pow_self (n := 2*n+1)
    unfold factor
    split <;> simp only <;> omega
  have den : 2^(u+n) < (2:ℕ)^(H+1) :=
    pow_lt_pow_right₀ (by decide) (Nat.lt_succ_of_le hu)
  have bound (x y : ℕ) (hx : x < 2^(H+1)) (hy : y ≤ 2^(2*n+1)) :
      (x * y ^ i).size ≤ storedBits n H := by
    rw [Nat.size_le, storedBits, pow_add, pow_mul]
    have power := (Nat.pow_le_pow_left hy i).trans (Nat.pow_le_pow_right (by positivity) hi)
    exact (Nat.mul_le_mul_left x power).trans_lt (Nat.mul_lt_mul_of_pos_right hx (by positivity))
  exact ⟨bound 1 _ ((one_le_pow₀ (by decide : 1 ≤ (2:ℕ))).trans_lt den) fac.1,
    bound _ _ den fac.2⟩

theorem square_bits (hq : q ∈ squares (grid (seed n u) n (height n u v))) :
    q.1.size ≤ 2 * storedBits n (height n u v) ∧
    q.2.size ≤ 2 * storedBits n (height n u v) := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  obtain ⟨hx, hy⟩ := grid_bits (by unfold height; omega) hp
  have bound {x b : ℕ} (h : x.size ≤ b) : (x*x).size ≤ 2*b := by
    rw [Nat.size_le, two_mul, pow_add]
    have lt := Nat.size_le.mp h
    exact (Nat.mul_le_mul_left x lt.le).trans_lt (Nat.mul_lt_mul_of_pos_right lt (by positivity))
  exact ⟨bound hx, bound hy⟩

theorem square_cast (q : Width) :
    ((((square q).1:ℚ) / (square q).2 : ℚ) : ℝ) = (value q)^2 := by
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
  exact value_square q

/-- The list indexed by the two witnesses can also be consumed with
positive rational squared widths and the real square-root convention. -/
theorem ContainsPair.squared {E : Type*} [NormedAddCommGroup E] {L : AddSubgroup E}
    {G : List Width} {a b : ℕ} (pair : ContainsPair L G a b) :
    ∃ (i j : Fin (squares G).length) (x y : ℚ), i ≤ j ∧
      x = ((squares G)[i].1:ℚ) / (squares G)[i].2 ∧
      y = ((squares G)[j].1:ℚ) / (squares G)[j].2 ∧
      0 < x ∧ x ≤ y ∧
      Admissible L a (Real.sqrt (x:ℝ)) ∧ Admissible L b (Real.sqrt (y:ℝ)) := by
  obtain ⟨i, j, hij, hle, ha, hb⟩ := pair
  let index := fun k : Fin G.length => Fin.cast (squares_length G).symm k
  have lookup (k : Fin G.length) : (squares G)[index k] = square G[k] := by
    simp [squares, index]
    rfl
  refine ⟨index i, index j, ((square G[i]).1:ℚ) / (square G[i]).2,
    ((square G[j]).1:ℚ) / (square G[j]).2, hij, by rw [lookup], by rw [lookup], ?_, ?_, ?_, ?_⟩
  · rw [← Rat.cast_pos (K := ℝ), square_cast]
    exact sq_pos_of_pos ha.1
  · rw [← Rat.cast_le (K := ℝ), square_cast, square_cast]
    exact pow_le_pow_left₀ ha.1.le hle 2
  · rwa [sqrt_square]
  · rwa [sqrt_square]

end CVPRelease.Grid
