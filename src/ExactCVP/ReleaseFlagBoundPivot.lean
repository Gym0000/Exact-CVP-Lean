import ExactCVP.ReleaseFlagBoundQuery

/-!
# Size of the entire integer suffix pivot

The evolving first column is a normalized prefix of the coefficients.
When the fold first changes a complementary column, its old value is a
unit column. Their supports are disjoint. Thus a single product bound
works on the entire matrix, regardless of the number of eliminations.
-/

namespace CVPRelease.FlagBound

open Spec
open FlagStep (Changes)
open LinftySVP.Algorithm (bits)
open LinftySVP.Layered.Main
open LinftySVP.Layered.Main.Impl.ReduceBasis
open CVPRelease.Completion.Fold (GcdInv gcdStep gcdInit mixCols)

variable {m n d b B K : ℕ} {A : Basis m n} {cs : Changes n}

/-- Both columns of the extended Euclidean recurrence are bounded,
including its stopping state at a zero first argument. -/
theorem xgcd_bound {r p : ℕ} {s t a c : ℤ}
    (left : Euclid.ColumnBound r s p a K) (right : Euclid.ColumnBound r t p c K) :
    (Nat.xgcdAux r s t p a c).2.1.natAbs ≤ K ∧
    (Nat.xgcdAux r s t p a c).2.2.natAbs ≤ K := by
  induction r using Nat.strong_induction_on generalizing p s t a c with
  | ind r ih =>
    by_cases hr : r = 0
    · subst r
      rw [Nat.xgcd_zero_left]
      exact ⟨left.previous, right.previous⟩
    have pos := Nat.pos_of_ne_zero hr
    rw [Nat.xgcdAux_rec pos, ← Int.natCast_ediv]
    exact ih _ (Nat.mod_lt p pos) (Euclid.advance left pos) (Euclid.advance right pos)

theorem bezout_bound {x y : ℤ} (one : 1 ≤ K) (hx : x.natAbs ≤ K) (hy : y.natAbs ≤ K) :
    (Int.gcdA x y).natAbs ≤ K ∧ (Int.gcdB x y).natAbs ≤ K := by
  have l : Euclid.ColumnBound x.natAbs 1 y.natAbs 0 K := ⟨one, by simp, by simpa⟩
  have r : Euclid.ColumnBound x.natAbs 0 y.natAbs 1 K := ⟨by simp, one, by simpa⟩
  have sign (a : ℤ) : (Bezout.polarity a).natAbs = 1 := by
    unfold Bezout.polarity
    split <;> rfl
  rw [← Bezout.leftSign, ← Bezout.rightSign, Int.natAbs_mul, Int.natAbs_mul, sign, sign,
    Nat.mul_one, Nat.mul_one]
  exact xgcd_bound l r

/-- The running gcd and each entry in the normalized first column are
bounded by the largest magnitude in the input. -/
theorem prefix_bounds {z : Coeff d} {o : Fin d} {S : Finset (Fin d)}
    {s : ℤ × Tiny.Change d} (ho : o ∈ S) (nz : z o ≠ 0)
    (hz : ∀ j, (z j).natAbs ≤ K) (inv : GcdInv z o S s) :
    s.1.natAbs ≤ K ∧ ∀ i, (s.2 i o).natAbs ≤ K ∧ (i ∉ S → s.2 i o = 0) := by
  have dvd : s.1 ∣ z o := inv.1.symm ▸ Finset.gcd_dvd ho
  have ne : s.1 ≠ 0 := ne_zero_of_dvd_ne_zero nz dvd
  refine ⟨(Int.natAbs_le_of_dvd_ne_zero dvd nz).trans (hz o), fun i => ?_⟩
  have eq := inv.2.2.1 i
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi] at eq
    refine ⟨?_, fun no => (no hi).elim⟩
    calc
      _ ≤ (s.2 i o).natAbs * s.1.natAbs := Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr ne)
      _ = (z i).natAbs := by rw [← Int.natAbs_mul, eq]
      _ ≤ K := hz i
  · rw [ite_eq_right hi] at eq
    have zero := (mul_eq_zero.mp eq).resolve_right ne
    exact ⟨by rw [zero]; exact Nat.zero_le _, fun _ => zero⟩

/-- Uniform quadratic magnitude bound for C5, including every complement. -/
theorem completion_bound (z : Coeff d) (hd : 0 < d) (nz : z ⟨0, hd⟩ ≠ 0)
    (hz : ∀ j, (z j).natAbs ≤ K) (i k : Fin d) :
    (C5.completion z i k).natAbs ≤ K * K := by
  let o : Fin d := ⟨0, hd⟩
  have one : 1 ≤ K := (Int.natAbs_pos.mpr nz).trans_le (hz o)
  have kk : K ≤ K * K := Nat.le_mul_of_pos_right _ one
  let P := fun (_ : ℕ) (s : ℤ × Tiny.Change d) =>
    ∀ r l, l ≠ o → (s.2 r l).natAbs ≤ K * K
  have start : P 0 ((z o).natAbs, gcdInit z o) := by
    intro r l hl
    change (gcdInit z o r l).natAbs ≤ _
    simp only [gcdInit, hl, and_false, ite_false]
    split
    · exact one.trans kk
    · exact Nat.zero_le _
  have step (j : Fin d) (s : ℤ × Tiny.Change d)
      (inv : GcdInv z o (insert o (Finset.Iio j)) s)
      (prev : P j.val s) : P (j.val + 1) (gcdStep z o s j) := by
    intro r l hl
    by_cases skip : j = o ∨ z j = 0
    · rw [gcdStep, ite_eq_left skip]
      exact prev r l hl
    have fresh : j ∉ insert o (Finset.Iio j) := by simp [(not_or.mp skip).1]
    obtain ⟨hg, col⟩ := prefix_bounds (Finset.mem_insert_self ..) nz hz inv
    obtain ⟨hu, hv⟩ := bezout_bound one hg (hz j)
    simp only [gcdStep, ite_eq_right skip, mixCols, ite_eq_right hl]
    by_cases lj : l = j
    · rw [ite_eq_left lj, inv.2.2.2 j fresh, Matrix.one_apply]
      by_cases rj : r = j
      · subst r
        rw [(col j).2 fresh, neg_zero, zero_mul, zero_add, ite_eq_left rfl, one_mul]
        exact hu.trans kk
      · rw [ite_eq_right rj, zero_mul, add_zero, Int.natAbs_mul, Int.natAbs_neg]
        exact Nat.mul_le_mul (col r).1 hv
    · rw [ite_eq_right lj]
      exact prev r l hl
  obtain ⟨inv, rest⟩ := CVPRelease.Completion.Fold.induction z hd P start step
  by_cases hk : k = o
  · subst k
    exact ((prefix_bounds (Finset.mem_univ _) nz hz inv).2 i).1.trans kk
  · exact rest i k hk

/-- Dropping trailing zeros, reversing indices and restoring the identity
tail preserve the bound, with no factor depending on the suffix length. -/
theorem pivot_bits {z : Coeff d} (nz : z ≠ 0) (hz : ∀ j, bits (z j) ≤ b) (i k : Fin d) :
    bits (Pivot.pivot z i k) ≤ 2 * b := by
  have ha := Pivot.active_pos nz
  have hf := Pivot.input_first nz
  let K := 2 ^ b - 1
  have input (j : Fin (Pivot.active z)) : (Pivot.input z j).natAbs ≤ K := by
    rw [Pivot.input_apply]
    exact Nat.le_pred_of_lt (Nat.size_le.mp (hz _))
  have one : 1 ≤ K := (Int.natAbs_pos.mpr hf).trans_le (input _)
  have hkk : 1 ≤ K * K := one.trans (Nat.le_mul_of_pos_right _ one)
  have bound : (Pivot.pivot z i k).natAbs ≤ K * K := by
    rw [Pivot.pivot_eq, Pivot.restore, Pivot.extend]
    split
    · split
      · exact completion_bound _ ha hf input _ _
      · exact Nat.zero_le _
    · split
      · exact hkk
      · exact Nat.zero_le _
  apply Nat.size_le.mpr
  rw [two_mul, pow_add]
  have lt : K < 2 ^ b := Nat.sub_lt (by positivity) (by decide)
  exact bound.trans_lt (Nat.mul_lt_mul_of_lt_of_le lt lt.le (by positivity))

theorem Accepted.pivot_bits (h : Accepted A cs) (hA : LinearIndependent ℚ A.col)
    (ha : ∀ r j, Spine.Fits B (A r j)) (i : Fin n) (r j : Fin (n - i.val)) :
    bits (cs i r j) ≤ 2 * coeffBits m n B := by
  obtain ⟨z, eq, nz, _, hw, _⟩ := h.pivot_witness hA ha i
  rw [eq]
  exact FlagBound.pivot_bits nz hw r j

end CVPRelease.FlagBound
