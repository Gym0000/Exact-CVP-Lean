import ExactCVP.ReleaseRectProgram
import CVPBase.Arithmetic.Width

/-!
# Bit length of a rectangular request

We bound the actual unreduced row accumulators. The weight width is paid
only once in the numerator, because different summands use different
weights. The denominator is independent of the weights.
-/

namespace CVPRelease.Rect

open GDD.External GDD.External.SD16 CVPBase.Distance
open Wire

variable {m n p w : ℕ} {z : GFH.Residues n p} {D : Forced.IntMatrix n}

/-- The pivot diagonal can attain the bound. The other pivot entries are
canonical representatives modulo `p`. This also covers the identity case. -/
theorem change_bound [NeZero p] (hD : kernelChange z = some D) (i k : Fin n) :
    (D i k).natAbs ≤ p := by
  have hp := Nat.pos_of_ne_zero (NeZero.ne p)
  have hid : ((1 : Forced.IntMatrix n) i k).natAbs ≤ p := by
    rw [Matrix.one_apply]
    split
    · exact hp
    · exact Nat.zero_le _
  cases hj : firstNonzero z with
  | none =>
    obtain rfl := firstNonzero_eq_none_iff.mp hj
    rw [kernelChange_zero, Option.some.injEq] at hD
    exact hD ▸ hid
  | some j =>
    simp only [kernelChange, hj] at hD
    split at hD
    · split at hD
      · obtain rfl := Option.some.inj hD
        rw [kernelMatrix, Matrix.updateRow_apply]
        split
        · rw [kernelRow]
          split
          · exact Int.natAbs_natCast p |>.le
          · rw [Int.natAbs_natCast]
            exact (ZMod.val_lt _).le
        · exact hid
      · contradiction
    · contradiction

private theorem add_width {x y : ℤ} (hx : x.natAbs.size ≤ w) (hy : y.natAbs.size ≤ w) :
    (x + y).natAbs.size ≤ w + 1 := by
  apply Nat.size_le.mpr
  rw [pow_succ]
  have := Int.natAbs_add_le x y
  have h1 := Nat.size_le.mp hx
  have h2 := Nat.size_le.mp hy
  omega

private theorem nat_mul_width (x y : ℕ) : (x * y).size ≤ x.size + y.size := by
  apply Nat.size_le.mpr
  rw [pow_add]
  exact (Nat.mul_le_mul_right _ (Nat.lt_size_self _).le).trans_lt
    (Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self _) (Nat.two_pow_pos _))

/-- Bound both fields before the final gcd reduction, including an empty row. -/
theorem accumulator_width (b : Fin n → ℚ) (d : Coeff n) (hd : ∀ i, (d i).natAbs.size ≤ w) :
    (Forced.computeEntry b d).den.size ≤ 1 + ∑ i, fractionLength (b i) ∧
    (Forced.computeEntry b d).num.natAbs.size ≤ 1 + (∑ i, fractionLength (b i)) + w := by
  induction n with
  | zero => simp [Forced.computeEntry]
  | succ n ih =>
    let t := Forced.computeEntry (fun i : Fin n => b i.succ) (fun i => d i.succ)
    let l := ∑ i : Fin n, fractionLength (b i.succ)
    have ht : t.den.size ≤ 1 + l ∧ t.num.natAbs.size ≤ 1 + l + w :=
      ih _ _ (fun i => hd i.succ)
    have he : Forced.computeEntry b d = Forced.Entry.addScaled (b 0) (d 0) t := by
      unfold t Forced.computeEntry
      rw [List.finRange_succ, List.foldr_cons, List.foldr_map]
    rw [he, Fin.sum_univ_succ, fractionLength_eq]
    change ((b 0).den * t.den).size ≤ 1 + (2 * _ + 4 + l) ∧
      ((b 0).num * d 0 * (t.den : ℤ) + t.num * ((b 0).den : ℤ)).natAbs.size ≤
        1 + (2 * _ + 4 + l) + w
    have hx := (mul_size ((b 0).num * d 0) (t.den : ℤ)).trans
      (Nat.add_le_add_right (mul_size _ _) _)
    have hy := mul_size t.num ((b 0).den : ℤ)
    rw [Int.natAbs_natCast] at hx hy
    have hd0 := hd 0
    constructor
    · exact (nat_mul_width _ _).trans (by omega)
    · apply le_trans (add_width (w := (b 0).num.natAbs.size + (b 0).den.size + w + 1 + l)
        (hx.trans (by omega)) (hy.trans (by omega)))
      omega

/-- Rational normalization never increases either field of a positive-denominator pair. -/
theorem toRat_width (t : Forced.Entry) (ht : 0 < t.den) :
    t.toRat.num.natAbs.size ≤ t.num.natAbs.size ∧ t.toRat.den.size ≤ t.den.size := by
  rw [Forced.Entry.toRat_eq t ht, Forced.Entry.value, ← Rat.mkRat_eq_div,
    ← Rat.normalize_eq_mkRat ht.ne', Rat.normalize_eq]
  change (t.num / (↑(t.num.natAbs.gcd t.den) : ℤ)).natAbs.size ≤ _ ∧
    (t.den / t.num.natAbs.gcd t.den).size ≤ _
  rw [Int.natAbs_ediv_of_dvd (Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _))]
  exact ⟨Nat.size_le_size (Nat.div_le_self ..), Nat.size_le_size (Nat.div_le_self ..)⟩

variable (A : Spec.Basis m n)

theorem row_length_le (i : Fin m) :
    (∑ k, fractionLength (A i k)) ≤ (Spec.svpBits A).length := by
  rw [svpBits_length]
  exact (Finset.single_le_sum (f := fun j => ∑ k, fractionLength (A j k))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (Nat.le_add_left ..)

theorem entry_count_le : m * n * 6 ≤ (Spec.svpBits A).length := by
  rw [svpBits_length]
  have h : (∑ _ : Fin m, ∑ _ : Fin n, 6) = m * n * 6 := by simp [Nat.mul_assoc]
  rw [← h]
  exact (Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun j _ => fractionLength_lower (A i j)).trans (Nat.le_add_left ..)

/-- Both canonical fields in each output position have controlled bit widths. -/
theorem query_entry_width [NeZero p] (hD : kernelChange z = some D) (i : Fin m) (j : Fin n) :
    (computeQuery A D i j).num.natAbs.size ≤ 1 + (Spec.svpBits A).length + p.size ∧
    (computeQuery A D i j).den.size ≤ 1 + (Spec.svpBits A).length := by
  let d : Coeff n := fun k => D k j
  have hd : ∀ k, (d k).natAbs.size ≤ p.size :=
    fun k => Nat.size_le_size (change_bound hD k j)
  have hw := accumulator_width (A i) d hd
  have ht := toRat_width _ (Forced.computeEntry_spec (A i) d).1
  have hl := row_length_le A i
  exact ⟨ht.1.trans (hw.2.trans (by omega)), ht.2.trans (hw.1.trans (by omega))⟩

end CVPRelease.Rect
