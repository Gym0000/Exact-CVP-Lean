import ExactCVP.ReleaseTilePriceRate
import ExactCVP.ReleaseWire

/-!
# Raw input bits of padded zero-weight triangle queries

The wire holds a single signed dimension followed by three square arrays.
This section counts bits in those lists, separately from execution time.
-/

namespace CVPRelease.TilePrice

open CVP.Checks.AVW.Minimum

variable {m p N h w : ℕ}

/-- Header followed by three tables, including each sign and delimiter. -/
def wireBound (p s : ℕ) : ℕ := 2 * s + 2 + 3 * (p * p) * (22 * s + 2)

theorem integer_rows_length (A : Fin m → Fin p → ℤ) :
    (CVPBase.Encoding.encode (Spec.rows A)).length =
      ∑ i, ∑ j, (2 * (A i j).natAbs.size + 2) := by
  rw [Wire.encode_length]
  induction m with
  | zero => simp [Spec.rows]
  | succ m ih =>
    rw [Wire.rows_succ, List.map_append, List.sum_append, List.map_ofFn, List.sum_ofFn,
      Fin.sum_univ_succ]
    exact congrArg (_ + ·) (ih (fun i : Fin m => A i.succ))

/-- Exact bit count in the physical AB, BC, AC order. -/
theorem zwtBits_length (A B C : Spec.Edge p) :
    (Spec.zwtBits A B C).length = 2 * p.size + 2 +
      ∑ i, ∑ j, (2 * (A i j).natAbs.size + 2 +
        (2 * (B i j).natAbs.size + 2) + (2 * (C i j).natAbs.size + 2)) := by
  rw [Spec.zwtBits, Wire.encode_length_append, Wire.encode_length_append,
    Wire.encode_length_append, Wire.encode_length_cons, Int.natAbs_natCast,
    show (CVPBase.Encoding.encode []).length = 0 from rfl, Nat.add_zero,
    integer_rows_length, integer_rows_length, integer_rows_length]
  simp only [Finset.sum_add_distrib, Nat.add_assoc]

/-- The allowed endpoint `p^11` is included. -/
theorem bounded_width {A : Spec.Edge p} (hA : Spec.Bounded A) :
    EdgeWidth (11 * p.size) A := by
  intro i j
  apply Nat.size_le.mpr
  rw [Nat.mul_comm 11, pow_mul]
  exact (hA i j).trans_lt (Nat.pow_lt_pow_left (Nat.lt_size_self p) (by decide))

/-- Even an all-zero matrix uses two bits per field. No hypothesis on the
side is needed for these wire bounds. -/
theorem zwtBits_length_bounds {A B C : Spec.Edge p}
    (hA : Spec.Bounded A) (hB : Spec.Bounded B) (hC : Spec.Bounded C) :
    2 * p.size + 2 + p * p * 6 ≤ (Spec.zwtBits A B C).length ∧
      (Spec.zwtBits A B C).length ≤ wireBound p p.size := by
  rw [zwtBits_length, wireBound]
  constructor
  · apply Nat.add_le_add_left
    calc
      _ = ∑ _ : Fin p, ∑ _ : Fin p, (6 : ℕ) := by simp [Nat.mul_assoc]
      _ ≤ _ := Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by omega
  · apply Nat.add_le_add_left
    calc
      _ ≤ ∑ _ : Fin p, ∑ _ : Fin p, (3 * (22 * p.size + 2)) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        have a := bounded_width hA i j
        have b := bounded_width hB i j
        have c := bounded_width hC i j
        omega
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        ring

theorem wire_length_le {q : Walk.Query p} (hq : Walk.Valid q) :
    (Signed.wire q).length ≤ wireBound p p.size :=
  (zwtBits_length_bounds hq.2.1 hq.2.2.1 hq.2.2.2).2

/-- A bit length for the side, valid also when padding is driven by height. -/
theorem padSize_size_le (hN : 0 < N) (hh : h ≤ heightBound w N.size) :
    (padSize N h).size ≤ w + 3 + N.size := by
  have d : dilation w ≤ 2 ^ (w + 3) := by
    have := Nat.lt_two_pow_self (n := w)
    rw [dilation, pow_add]
    omega
  apply Nat.size_le.mpr
  rw [pow_add]
  exact (padSize_lt hN hh).trans_le (Nat.mul_le_mul d (Nat.lt_size_self N).le)

/-- A single padded input has a quadratic bound in the original side,
with a polynomial coefficient in the two widths. -/
theorem padded_wireBound (hN : 0 < N) (hh : h ≤ heightBound w N.size) :
    wireBound (padSize N h) (padSize N h).size ≤
      wireBound (dilation w) (w + 3 + N.size) * N^2 := by
  have bits := padSize_size_le hN hh
  have side := (padSize_lt hN hh).le
  rw [wireBound, wireBound, Nat.add_mul _ _ (N^2)]
  apply Nat.add_le_add
  · exact (show 2 * (padSize N h).size + 2 ≤ 2 * (w + 3 + N.size) + 2 by omega).trans
      (Nat.le_mul_of_pos_right _ (pow_pos hN 2))
  · calc
      _ ≤ 3 * (dilation w * N * (dilation w * N)) * (22 * (w + 3 + N.size) + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.mul_le_mul side side)) (by omega)
      _ = _ := by ring

theorem padded_wire_length (hN : 0 < N) (hh : h ≤ heightBound w N.size)
    {q : Walk.Query (padSize N h)} (hq : Walk.Valid q) :
    (Signed.wire q).length ≤ wireBound (dilation w) (w + 3 + N.size) * N^2 :=
  (wire_length_le hq).trans (padded_wireBound hN hh)

#print axioms wireBound
#print axioms integer_rows_length
#print axioms zwtBits_length
#print axioms bounded_width
#print axioms zwtBits_length_bounds
#print axioms wire_length_le
#print axioms padSize_size_le
#print axioms padded_wireBound
#print axioms padded_wire_length

end CVPRelease.TilePrice
