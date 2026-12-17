import ExactCVP.ReleaseSVPBoostFinite

/-!
# Operand sizes for a comparison

These deliberately loose polynomials count magnitude bits. The bound
covers the long, legitimate fields of a failed trial as well as the
selected words. The dot-product estimate follows the order of Exact.sum.
-/

namespace CVPRelease.SVPBoost

open Spec (Basis Coeff svpBits)
open LinftySVP.Algorithm (Program)
open RationalChart
open Scalar (Fraction)
open Scalar.Fraction (encode)
open ScalarBounds (ratBits ratBits_le ratBits_intCast size_mul size_add)

variable {m n a b T k : ℕ} {Q : Basis m n} {S : Program}

def inputWidth (l : ℕ) := l*l + 1
def rowWidth (l : ℕ) := l * (l + inputWidth l + 1) + 1
def scoreWidth (l : ℕ) := l * (rowWidth l + rowWidth l + 1) + 1

private theorem reduced {z : ℤ} {d : ℕ} {q : ℚ} (hd : d ≠ 0)
    (eq : Fraction.reduce z d = encode q) (num : z.natAbs.size ≤ a) (den : d.size ≤ a) :
    ratBits q ≤ a := by
  rw [Fraction.reduce, ite_eq_right hd] at eq
  have hn := congrArg Fraction.num eq
  have hden := congrArg Fraction.den eq
  change z / (z.natAbs.gcd d : ℤ) = q.num at hn
  change d / z.natAbs.gcd d = q.den at hden
  rw [ratBits_le, ← hn, ← hden]
  exact ⟨(Nat.size_le_size (Int.natAbs_ediv_le_natAbs _ _)).trans num,
    (Nat.size_le_size (Nat.div_le_self ..)).trans den⟩

theorem cross_width {x y : ℚ} (hx : ratBits x ≤ a) (hy : ratBits y ≤ b) :
    (x.num * ↑y.den).natAbs.size ≤ a+b := by
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  exact size_mul (ratBits_le.mp hx).1 (ratBits_le.mp hy).2

theorem mul_width {x y : ℚ} (hx : ratBits x ≤ a) (hy : ratBits y ≤ b) :
    ratBits (Exact.mul x y) ≤ a+b := by
  rw [Exact.mul_eq]
  refine reduced (Nat.mul_ne_zero x.den_nz y.den_nz)
    (z := x.num * y.num) (Fraction.mul_eq x y) ?_
    (size_mul (ratBits_le.mp hx).2 (ratBits_le.mp hy).2)
  rw [Int.natAbs_mul]
  exact size_mul (ratBits_le.mp hx).1 (ratBits_le.mp hy).1

theorem add_width {x y : ℚ} (hx : ratBits x ≤ a) (hy : ratBits y ≤ b) :
    ratBits (Exact.add x y) ≤ a+b+1 := by
  rw [Exact.add_eq]
  refine reduced (Nat.mul_ne_zero x.den_nz y.den_nz)
    (z := x.num * y.den + y.num * x.den) (Fraction.add_eq x y) ?_
    (Nat.le_succ_of_le (size_mul (ratBits_le.mp hx).2 (ratBits_le.mp hy).2))
  have rev := cross_width hy hx
  rw [Nat.add_comm b] at rev
  exact (Nat.size_le_size (Int.natAbs_add_le _ _)).trans (size_add (cross_width hx hy) rev)

theorem sum_width {f : Fin n → ℚ} (h : ∀ i, ratBits (f i) ≤ a) :
    ratBits (Exact.sum n f) ≤ n * (a+1) + 1 := by
  induction n with
  | zero =>
    rw [Exact.sum, Exact.zero_eq, ratBits_le]
    rw [Nat.zero_mul]
    exact ⟨Nat.zero_le _, le_rfl⟩
  | succ n ih =>
    rw [Exact.sum, Nat.succ_mul]
    exact (add_width (h _) (ih (fun i => h i.succ))).trans (by omega)

theorem entry_width (Q : Basis m n) (i : Fin m) (j : Fin n) :
    ratBits (Q i j) ≤ (svpBits Q).length := by
  have hj := Finset.single_le_sum (f := fun k => Wire.fractionLength (Q i k))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have hi := Finset.single_le_sum (f := fun r => ∑ k, Wire.fractionLength (Q r k))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have h := hj.trans hi
  rw [Wire.fractionLength_eq] at h
  rw [ratBits_le, Wire.svpBits_length]
  omega

/-- A candidate is either a column or an actual decoded guest tuple.
It need not be nonzero, short, or a winner. -/
def Candidate (S : Program) (Q : Basis m n) (T : ℕ) (z : Coeff n) : Prop :=
  (∃ j, z = unit j) ∨ some z ∈ (Decode.kernel S (svpBits Q) T n).support

theorem candidate_width (pos : 0 < n) {z : Coeff n} (h : Candidate S Q T z) (j : Fin n) :
    (z j).natAbs.size ≤ inputWidth (svpBits Q).length := by
  rcases h with ⟨i, rfl⟩ | mem
  · unfold unit inputWidth
    split <;> simp
  · have le : 2 * (z j).natAbs.size + 3 ≤ (svpBits Q).length ^ 2 :=
      coordinate_width (Decode.kernel_widths pos mem) j
    rw [sq] at le
    unfold inputWidth
    omega

theorem incumbent_candidate (pos : 0 < n) (tie : Tie n) {xs : Tape n}
    (hs : xs ∈ (tapes S Q T k).support) (i : ℕ) :
    Candidate S Q T (select Q pos tie (xs.take i)) := by
  rcases (select_spec Q pos tie (xs.take i)).source with eq | mem
  · rw [eq]
    exact Or.inl (fallback_spec Q pos tie).1
  · exact Or.inr (((tapes_support xs).mp hs).2 _ (List.mem_of_mem_take mem))

theorem point_width (pos : 0 < n) (hQ : LinearIndependent ℚ Q.col)
    {z : Coeff n} (h : Candidate S Q T z) (i : Fin m) :
    ratBits (Exact.point Q z i) ≤ rowWidth (svpBits Q).length := by
  have int (j : Fin n) : ratBits (Exact.integer (z j)) ≤ inputWidth (svpBits Q).length := by
    rw [Exact.integer_eq]
    exact ratBits_intCast (Nat.succ_pos _) (candidate_width pos h j)
  have hn := ShortBits.rank_cost Q hQ
  exact (sum_width (fun j => mul_width (entry_width Q i j) (int j))).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _)

theorem score_width (pos : 0 < n) (hQ : LinearIndependent ℚ Q.col)
    {z : Coeff n} (h : Candidate S Q T z) :
    ratBits (score Q z) ≤ scoreWidth (svpBits Q).length := by
  have hm : m ≤ (svpBits Q).length := by
    have : m ≤ m*n := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left m pos
    rw [ShortBits.svp_length_eq]
    omega
  have point := point_width pos hQ h
  exact (sum_width (fun i => mul_width (point i) (point i))).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hm) _)

/-- Both integer products appearing in either order comparison fit this
single bound. The same bound applies to a comparison of two unit tuples. -/
theorem comparison_width (pos : 0 < n) (hQ : LinearIndependent ℚ Q.col)
    {x y : Coeff n} (hx : Candidate S Q T x) (hy : Candidate S Q T y) :
    let u := score Q x
    let v := score Q y
    let b := scoreWidth (svpBits Q).length
    (u.num * ↑v.den).natAbs.size ≤ 2*b ∧ (v.num * ↑u.den).natAbs.size ≤ 2*b := by
  have a := score_width pos hQ hx
  have b := score_width pos hQ hy
  simp only [two_mul]
  exact ⟨cross_width a b, cross_width b a⟩

#print axioms inputWidth
#print axioms rowWidth
#print axioms scoreWidth
#print axioms reduced
#print axioms cross_width
#print axioms mul_width
#print axioms add_width
#print axioms sum_width
#print axioms entry_width
#print axioms candidate_width
#print axioms incumbent_candidate
#print axioms point_width
#print axioms score_width
#print axioms comparison_width

end CVPRelease.SVPBoost
