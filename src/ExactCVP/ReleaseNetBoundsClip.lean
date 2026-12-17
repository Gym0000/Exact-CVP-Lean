import ExactCVP.ReleaseNetBoundsPoint

/-!
# The integer comparison in the clipping pass

The two folds in the actual score function use signed pairs with no
intermediate cancellation. A bound for every sublist covers every tail
of a right fold, including its initial pair (0, 1).
-/

namespace CVPRelease.NetBounds

open Spec CVP.FixedMoves CVPBase.Distance
open Moves (Fraction addFraction squareFraction sumFraction score)

/-- Either component of a signed pair. -/
def PairBound (p : Fraction) (w : ℕ) : Prop :=
  p.1.natAbs.size ≤ w ∧ p.2.natAbs.size ≤ w

/-- Each addition uses one carry bit, in addition to the two widths.
The initial denominator contributes one bit. -/
def sumBits (k w : ℕ) : ℕ := k * (w + 1) + 1

def rowBits (n L w : ℕ) : ℕ := sumBits n (L + w)

def scoreBits (m n L w : ℕ) : ℕ := sumBits m (2 * rowBits n L w)

def testBits (m n L w u : ℕ) : ℕ := 2 * (u + 1) + scoreBits m n L w

variable {m n L w a b u U : ℕ} {A : Basis m n} {v : Coeff n}
  {p q : Fraction}

theorem PairBound.mono (hp : PairBound p a) (h : a ≤ b) : PairBound p b :=
  ⟨hp.1.trans h, hp.2.trans h⟩

theorem PairBound.products (hp : PairBound p a) (hq : PairBound q b) :
    (p.1 * q.2).natAbs.size ≤ a + b ∧ (q.1 * p.2).natAbs.size ≤ a + b ∧
      (p.2 * q.2).natAbs.size ≤ a + b :=
  ⟨(mul_size ..).trans (Nat.add_le_add hp.1 hq.2),
   (mul_size ..).trans ((Nat.add_le_add hq.1 hp.2).trans_eq (Nat.add_comm ..)),
   (mul_size ..).trans (Nat.add_le_add hp.2 hq.2)⟩

theorem PairBound.add (hp : PairBound p a) (hq : PairBound q b) :
    PairBound (addFraction p q) (a + b + 1) := by
  obtain ⟨h₁, h₂, h₃⟩ := hp.products hq
  refine ⟨?_, h₃.trans (Nat.le_succ _)⟩
  change (p.1 * q.2 + q.1 * p.2).natAbs.size ≤ _
  rw [Nat.size_le, pow_succ]
  have := Int.natAbs_add_le (p.1 * q.2) (q.1 * p.2)
  have h := Nat.size_le.mp h₁
  have h' := Nat.size_le.mp h₂
  omega

theorem PairBound.square (hp : PairBound p a) : PairBound (squareFraction p) (2*a) := by
  rw [two_mul]
  exact ⟨(mul_size ..).trans (Nat.add_le_add hp.1 hp.1),
    (mul_size ..).trans (Nat.add_le_add hp.2 hp.2)⟩

theorem fraction_fold {xs : List Fraction} (hx : ∀ x ∈ xs, PairBound x w) :
    PairBound (xs.foldr addFraction (0, 1)) (sumBits xs.length w) := by
  induction xs with
  | nil => simp [PairBound, sumBits]
  | cons p xs ih =>
    have hp := hx p List.mem_cons_self
    have ht := ih fun x h => hx x (List.mem_cons_of_mem _ h)
    rw [List.foldr_cons, List.length_cons]
    exact (hp.add ht).mono (by unfold sumBits; rw [Nat.succ_mul]; omega)

/-- On a sublist the estimate still uses the original number of positions. -/
theorem fraction_partial {f : Fin n → Fraction} (hf : ∀ i, PairBound (f i) w)
    {xs : List Fraction} (hx : xs.Sublist (List.ofFn f)) :
    PairBound (xs.foldr addFraction (0, 1)) (sumBits n w) := by
  have hlen : xs.length ≤ n := by simpa using hx.length_le
  apply PairBound.mono (a := sumBits xs.length w)
  · apply fraction_fold
    intro p hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (hx.subset hp)
    exact hf i
  · unfold sumBits
    gcongr

theorem fraction_sum {f : Fin n → Fraction} (hf : ∀ i, PairBound (f i) w) :
    PairBound (sumFraction f) (sumBits n w) :=
  fraction_partial hf (List.Sublist.refl _)

/-- Exactly the signed term and squared row used in 'Moves.score'. -/
def rowTerm (A : Basis m n) (v : Coeff n) (i : Fin m) (j : Fin n) : Fraction :=
  ((A i j).num * v j, Int.ofNat (A i j).den)

def squareRow (A : Basis m n) (v : Coeff n) (i : Fin m) : Fraction :=
  squareFraction (sumFraction (rowTerm A v i))

theorem row_term (hl : (svpBits A).length ≤ L) (hv : Words v w) (i : Fin m) (j : Fin n) :
    PairBound (rowTerm A v i j) (L + w) := by
  have he := input_fields hl i j
  refine ⟨(mul_size ..).trans (Nat.add_le_add (by omega) (hv j)), ?_⟩
  change ((↑(A i j).den : ℤ)).natAbs.size ≤ _
  rw [Int.natAbs_natCast]
  omega

theorem radius_size (hu : u ≤ U) : (Int.ofNat (Nat.pow 2 u)).natAbs.size ≤ U + 1 := by
  change (2^u : ℕ).size ≤ _
  exact Nat.size_le.mpr (pow_lt_pow_right₀ (by decide) (Nat.lt_succ_of_le hu))

/-- The raw integers operated on by the clipping predicate, and the coefficient
and normalized rational coordinates retained at this position. -/
structure ClipBounds (A : Basis m n) (v : Coeff n) (u L w U : ℕ) : Prop where
  input : PointBounds A v L w
  term : ∀ i j, PairBound (rowTerm A v i j) (L + w)
  rowPartial : ∀ i (xs : List Fraction), xs.Sublist (List.ofFn (rowTerm A v i)) →
    PairBound (xs.foldr addFraction (0, 1)) (rowBits n L w)
  row : ∀ i, PairBound (sumFraction (rowTerm A v i)) (rowBits n L w)
  squaredRow : ∀ i, PairBound (squareRow A v i) (2 * rowBits n L w)
  scorePartial : ∀ xs : List Fraction, xs.Sublist (List.ofFn (squareRow A v)) →
    PairBound (xs.foldr addFraction (0, 1)) (scoreBits m n L w)
  total : PairBound (score A v) (scoreBits m n L w)
  radius : (Int.ofNat (Nat.pow 2 u)).natAbs.size ≤ U + 1
  radiusSquared : let r := Int.ofNat (Nat.pow 2 u)
                  (r * r).natAbs.size ≤ 2 * (U + 1)
  threshold : let r := Int.ofNat (Nat.pow 2 u)
              (r * r * (score A v).2).natAbs.size ≤ testBits m n L w U
  clipped : PointBounds A (Moves.clip A u v) L w
  norm : ‖point A (Moves.clip A u v)‖ ≤ (2 : ℝ)^u

theorem Words.clip (hv : Words v w) (A : Basis m n) (u : ℕ) : Words (Moves.clip A u v) w := by
  unfold Moves.clip
  split
  · exact hv
  · exact Words.zero _ _

theorem clip_bounds (hl : (svpBits A).length ≤ L) (hv : Words v w) (hu : u ≤ U) :
    ClipBounds A v u L w U := by
  have term := row_term hl hv
  have row (i : Fin m) : PairBound (sumFraction (rowTerm A v i)) (rowBits n L w) :=
    fraction_sum (term i)
  have sq (i : Fin m) : PairBound (squareRow A v i) (2 * rowBits n L w) := (row i).square
  have total : PairBound (score A v) (scoreBits m n L w) := fraction_sum sq
  let r := Int.ofNat (Nat.pow 2 u)
  have hr := radius_size hu
  have hr2 : (r*r).natAbs.size ≤ 2 * (U + 1) :=
    (mul_size ..).trans ((Nat.add_le_add hr hr).trans_eq (two_mul _).symm)
  exact ⟨point_bounds hl hv, term, fun i _ h => fraction_partial (term i) h, row, sq,
    fun _ h => fraction_partial sq h, total, hr, hr2,
    (mul_size ..).trans (Nat.add_le_add hr2 total.2),
    point_bounds hl (hv.clip A u), Moves.clip_bound A u v⟩

end CVPRelease.NetBounds
