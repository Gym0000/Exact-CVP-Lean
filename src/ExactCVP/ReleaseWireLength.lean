import ExactCVP.ReleaseWireFields

/-!
# Exact wire lengths

The unary prefix and the payload have equal length. The zero delimiter
and the sign cost two more bits per integer, even for a zero magnitude.
-/

namespace CVPRelease.Wire

open Spec CVPBase.Encoding

variable {m n : ℕ}

theorem encode_length_cons (z : ℤ) (zs : List ℤ) :
    (encode (z :: zs)).length = 2 * z.natAbs.size + 2 + (encode zs).length := by
  simp [encode]

theorem encode_length_append (xs ys : List ℤ) :
    (encode (xs ++ ys)).length = (encode xs).length + (encode ys).length := by
  rw [encode, List.map_append, pack_append, List.length_append]
  rfl

/-- Exact bit cost of a list of canonical signed integers. -/
theorem encode_length (zs : List ℤ) :
    (encode zs).length = (zs.map fun z => 2 * z.natAbs.size + 2).sum := by
  induction zs with
  | nil => rfl
  | cons z zs ih => rw [encode_length_cons, ih, List.map_cons, List.sum_cons]

/-- The status bit is charged separately from the signed coefficient fields. -/
theorem answer_length (z : Coeff n) :
    (answer z).length = (∑ i, (2 * (z i).natAbs.size + 2)) + 1 := by
  rw [answer, List.length_cons, encode_length, List.map_ofFn, List.sum_ofFn]
  rfl

/-- Compute the bit cost of a rational without constructing its digit lists.
Zero has an empty magnitude, while a positive magnitude uses one more bit
than its floor logarithm. -/
def fractionLength (q : ℚ) : ℕ :=
  let width (n : ℕ) := if n = 0 then 0 else n.log2 + 1
  2 * (width q.num.natAbs + width q.den) + 4

/-- Relate the cost calculation to the widths used by the actual encoder. -/
theorem fractionLength_eq (q : ℚ) :
    fractionLength q = 2 * (q.num.natAbs.size + q.den.size) + 4 := by
  have width (a : ℕ) : a.size = if a = 0 then 0 else a.log2 + 1 := by
    split
    · subst a
      rfl
    · rename_i h
      exact Nat.le_antisymm (Nat.size_le.mpr Nat.lt_log2_self)
        (Nat.lt_size.mpr (Nat.log2_self_le h))
  rw [width, width]
  rfl

theorem encode_fractions_length (qs : List ℚ) :
    (encode (fractions qs)).length = (qs.map fractionLength).sum := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [fractions_cons, encode_length_cons, encode_length_cons, Int.natAbs_natCast,
      ih, List.map_cons, List.sum_cons, fractionLength_eq]
    omega

theorem encode_rows_length (B : Fin m → Fin n → ℚ) :
    (encode (fractions (rows B))).length = ∑ i, ∑ j, fractionLength (B i j) := by
  rw [encode_fractions_length]
  induction m with
  | zero => simp [rows]
  | succ m ih =>
    rw [rows_succ, List.map_append, List.sum_append, List.map_ofFn, List.sum_ofFn,
      Fin.sum_univ_succ]
    exact congrArg (_ + ·) (ih (fun i : Fin m => B i.succ))

/-- Both dimensions are present even when there are no matrix entries. -/
theorem svpBits_length (B : Basis m n) :
    (svpBits B).length = 2 * (m.size + n.size) + 4 + ∑ i, ∑ j, fractionLength (B i j) := by
  change (encode ((m : ℤ) :: (n : ℤ) :: fractions (rows B))).length = _
  rw [encode_length_cons, encode_length_cons, Int.natAbs_natCast, Int.natAbs_natCast,
    encode_rows_length B]
  omega

/-- The CVP target follows the complete basis, with one fraction per row. -/
theorem cvpBits_length (B : Basis m n) (t : Fin m → ℚ) :
    (cvpBits B t).length = 2 * (m.size + n.size) + 4 +
      (∑ i, ∑ j, fractionLength (B i j)) + ∑ i, fractionLength (t i) := by
  rw [cvpBits, encode_length_append, encode_fractions_length, List.map_ofFn, List.sum_ofFn]
  exact congrArg (· + ∑ i, fractionLength (t i)) (svpBits_length B)

end CVPRelease.Wire
