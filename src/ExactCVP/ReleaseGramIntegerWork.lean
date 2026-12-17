import ExactCVP.ReleaseGramIntegerWidth

/-!
# Intermediate products and reduced output fractions

Exact division gives the sharper bound on the subtraction directly from
the input divisor and the output coordinate. A reduction of any of the
readout fractions can only shrink its two fields.
-/

namespace CVPRelease.GramInteger

open GramCore CVPBase RationalChart Spine

variable {m n B w : ℕ} {A : Data m n} {v x y z t : Column m} {d e : ℤ}

/-- All intermediate integers in the numerator of a single projection. -/
structure BlendBound (w : ℕ) (e : ℤ) (v x y : Column m) : Prop where
  first : ∀ r, (e * y r).natAbs.size ≤ w
  second : ∀ r, (dot v x * v r).natAbs.size ≤ w
  difference : ∀ r, (e * y r - dot v x * v r).natAbs.size ≤ w

theorem mul_size {a b : ℕ} (hd : d.natAbs.size ≤ a) (he : e.natAbs.size ≤ b) :
    (d * e).natAbs.size ≤ a + b := by
  rw [Int.natAbs_mul, Nat.size_le, pow_add]
  exact Nat.mul_lt_mul_of_lt_of_le (Nat.size_le.mp hd) (Nat.size_le.mp he).le (by positivity)

theorem ExactUpdate.work (h : ExactUpdate d e v x y z)
    (hd : d.natAbs.size ≤ w) (he : e.natAbs.size ≤ w)
    (hl : (dot v x).natAbs.size ≤ w) (hv : ∀ r, (v r).natAbs.size ≤ w)
    (hy : ∀ r, (y r).natAbs.size ≤ w) (hz : ∀ r, (z r).natAbs.size ≤ w) :
    BlendBound (w + w) e v x y := by
  refine ⟨fun r => mul_size he (hy r), fun r => mul_size hl (hv r), ?_⟩
  intro r
  rw [h.numerator]
  exact mul_size hd (hz r)

/-- There is no extra carry bit in this bound for the signed difference. -/
theorem run_work (hA : LinearIndependent ℚ (basis A).col)
    (ha : ∀ j r, (A j r).natAbs.size ≤ B) (ht : ∀ r, (t r).natAbs.size ≤ B) (i : Fin n) :
    let s := run A t i.val
    let v := s.cols i
    let e := dot v (A i)
    (∀ j, i < j → BlendBound (workBits m n B) e v (A j) (s.cols j)) ∧
      BlendBound (workBits m n B) e v t s.target := by
  have h := run_step_exact hA t i
  have old := run_bounded hA ha ht i.val
  have new := run_bounded hA ha ht (i.val + 1)
  dsimp only
  rw [← h.pivot]
  exact ⟨fun j hij => (h.cols j hij).work old.denom new.denom
    (old.pairing i (A j) (ha j)) (old.cols i) (old.cols j) (new.cols j),
    h.target.work old.denom new.denom (old.pairing i t ht) (old.cols i) old.target new.target⟩

/-- Passing to a reduced fraction preserves a shared magnitude budget. -/
theorem div_fits (hd : d.natAbs.size ≤ w) (he : e.natAbs.size ≤ w) (hne : e ≠ 0) :
    Fits w (Exact.div (Exact.integer d) (Exact.integer e)) := by
  rw [Exact.div_eq, Exact.integer_eq, Exact.integer_eq, ← Rat.divInt_eq_div]
  obtain ⟨a, h₁, h₂⟩ := Rat.num_den_mk hne (rfl : Rat.divInt d e = _)
  have ha : 0 < a.natAbs := Int.natAbs_pos.mpr (fun h => hne (by rw [h₂, h, zero_mul]))
  have hn := Nat.size_le.mp hd
  have hq := Nat.size_le.mp he
  rw [h₁, Int.natAbs_mul] at hn
  rw [h₂, Int.natAbs_mul, Int.natAbs_natCast] at hq
  exact ⟨(Nat.le_mul_of_pos_left _ ha).trans_lt hn, (Nat.le_mul_of_pos_left _ ha).trans_lt hq⟩

/-- Uniform bounds for both reduced fields of every output recovered from
the final table. The coordinate bound applies to any further bounded input. -/
theorem run_output_width (hA : LinearIndependent ℚ (basis A).col)
    (ha : ∀ j r, (A j r).natAbs.size ≤ B) (ht : ∀ r, (t r).natAbs.size ≤ B) :
    let s := run A t n
    let w := storeBits m n B
    (∀ i, (∀ r, Fits w (gsVector A s i r)) ∧ Fits w (lengthSq A s i) ∧
      ∀ x : Column m, (∀ r, (x r).natAbs.size ≤ B) → Fits w (coordinate A s i x)) ∧
    ∀ r, Fits w (unscale s.denom s.target r) := by
  have h := run_correct hA t (le_refl n)
  have hb := run_bounded hA ha ht n
  refine ⟨fun i => ?_, fun r => div_fits (hb.target r) hb.denom (h.positive hA).ne'⟩
  have prev := run_correct hA t i.isLt.le
  have hd : scale A (run A t n) i.val i.isLt.le = (run A t i.val).denom :=
    Int.cast_injective (α := ℚ) ((h.scale_eq i.isLt.le).trans prev.denom.symm)
  have hsize : (scale A (run A t n) i.val i.isLt.le).natAbs.size ≤ storeBits m n B :=
    hd.symm ▸ prev.denom_size ha
  have hn : scale A (run A t n) i.val i.isLt.le ≠ 0 :=
    hd.symm ▸ (prev.positive hA).ne'
  have he := hb.pairing i (A i) (ha i)
  exact ⟨fun r => div_fits (hb.cols i r) hsize hn, div_fits he hsize hn,
    fun x hx => div_fits (hb.pairing i x hx) he ((h.frozen i i.isLt).diagonal_pos hA).ne'⟩

/-- Both reduced fields at every cut obey the same integer input budget.
Columns before the cut have zero rational projection, although their
frozen slots still contain the earlier pivots. -/
theorem run_projection_width (hA : LinearIndependent ℚ (basis A).col)
    (ha : ∀ j r, (A j r).natAbs.size ≤ B) (ht : ∀ r, (t r).natAbs.size ≤ B)
    {k : ℕ} (hk : k ≤ n) :
    (∀ r, Fits (storeBits m n B) (projectOff (basis A) k (GramCore.cast t) r)) ∧
    ∀ j r, Fits (storeBits m n B) (projectOff (basis A) k ((basis A).col j) r) := by
  have h := run_correct hA t hk
  have hb := run_bounded hA ha ht k
  have hd := (h.positive hA).ne'
  constructor
  · rw [← h.target.unscale_eq hA h.denom]
    exact fun r => div_fits (hb.target r) hb.denom hd
  intro j r
  rcases lt_or_ge j.val k with hj | hj
  · rw [ProjectionBits.projectOff_col_zero _ hj, Pi.zero_apply]
    have hz : (0 : ℤ).natAbs.size ≤ storeBits m n B := Nat.zero_le _
    simpa only [Exact.div_eq, Exact.integer_eq, Int.cast_zero, zero_div] using
      div_fits hz hb.denom hd
  · rw [basis_col, ← (h.cols j hj).unscale_eq hA h.denom]
    exact div_fits (hb.cols j r) hb.denom hd

end CVPRelease.GramInteger
