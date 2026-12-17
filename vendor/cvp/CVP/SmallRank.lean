module

public import CVP.Candidates
public import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Finite-rank fallback by reverse enumeration

The input contract is a rational triangular decomposition of the squared
distance with the adjacent length bound supplied by LLL. Recompute a
nearest-plane comparison for *each* fixed suffix. The enumeration size
depends only on the rank and not on the aspect ratio or the target.
This is a correctness and branching theorem, not a RAM bound for LLL.
-/

@[expose] public section
namespace CVP.SmallRank
open CVPBase.Distance CVP.Candidates

abbrev Coeff (n : ℕ) := Fin n → ℤ

structure Triangular (n : ℕ) where
  weight : Fin n → ℚ
  center : Fin n → Coeff n → ℚ
  positive : ∀ i, 0 < weight i
  adjacent : ∀ i j, j.val = i.val + 1 → weight i ≤ 2 * weight j
  suffix : ∀ i x y, (∀ j, i < j → x j = y j) → center i x = center i y

variable {m n : ℕ} (T : Triangular n) (B : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ)

def term (z : Coeff n) (i : Fin n) : ℚ :=
  T.weight i * ((z i : ℚ) - T.center i z)^2

/-- Constants in the objective, including the squared orthogonal part of
a rectangular target, disappear in pairwise comparisons. -/
def Represents : Prop :=
  ∀ x y, squared B t x ≤ squared B t y ↔ ∑ i, term T x i ≤ ∑ i, term T y i

theorem chain (i j : Fin n) (hij : i ≤ j) :
    T.weight i ≤ (2 : ℚ) ^ n * T.weight j := by
  have h (l : ℕ) (hi : i.val ≤ l) (hl : l < n) :
      T.weight i ≤ (2 : ℚ) ^ (l - i.val) * T.weight ⟨l, hl⟩ := by
    induction l, hi using Nat.le_induction with
    | base => simp
    | succ l hi ih =>
      have hlt : l < n := by omega
      refine (ih hlt).trans ?_
      rw [show l + 1 - i.val = l - i.val + 1 by omega, pow_succ, mul_assoc]
      exact mul_le_mul_of_nonneg_left (T.adjacent _ _ rfl) (by positivity)
  exact (h j.val hij j.isLt).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (by omega)) (T.positive j).le)

/-- Round exactly the first k coordinates in reverse order, keeping the
suffix fixed. This comparison vector is used only in the proof. -/
def nearest : ℕ → Coeff n → Coeff n
  | 0, z => z
  | k+1, z =>
    if hk : k < n then
      let i : Fin n := ⟨k, hk⟩
      nearest k (Function.update z i (round (T.center i z)))
    else z

theorem nearest_spec (k : ℕ) (hk : k ≤ n) (z : Coeff n) :
    (∀ i : Fin n, k ≤ i.val → nearest T k z i = z i) ∧
    (∀ i : Fin n, i.val < k → term T (nearest T k z) i ≤ T.weight i / 4) := by
  induction k generalizing z with
  | zero => exact ⟨fun _ _ => rfl, by simp⟩
  | succ k ih =>
    let i : Fin n := ⟨k, hk⟩
    let y := Function.update z i (round (T.center i z))
    have step : nearest T (k+1) z = nearest T k y := by
      rw [nearest, dite_eq_left (show k < n from hk)]
    obtain ⟨keep, small⟩ := ih (by omega) y
    have same (j : Fin n) (h : i < j) : nearest T k y j = z j :=
      (keep j (Nat.le_of_lt h)).trans (Function.update_of_ne h.ne' _ _)
    rw [step]
    refine ⟨same, fun j hj => ?_⟩
    by_cases eq : j = i
    · subst j
      have center := T.suffix i _ _ same
      have c : nearest T k y i = round (T.center i z) :=
        (keep i le_rfl).trans (Function.update_self ..)
      rw [term, center, c]
      have sq : ((round (T.center i z) : ℚ) - T.center i z)^2 ≤ (1/2 : ℚ)^2 := by
        rw [sub_sq_comm, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_round _) _
      exact (mul_le_mul_of_nonneg_left sq (T.positive i).le).trans_eq (by ring)
    · have ne : j.val ≠ k := fun h => eq (Fin.ext h)
      exact small j (by omega)

def radius (n : ℕ) := n * 2^n + 2

/-- Every optimum has its next coordinate in a rank-only interval
around the center determined by the already fixed suffix. -/
theorem coordinate_bound (rep : Represents T B t) {z : Coeff n} (hz : Closest B t z)
    (j : Fin n) : |z j - round (T.center j z)| ≤ (radius n : ℤ) := by
  let y := nearest T (j.val+1) z
  obtain ⟨keep, small⟩ := nearest_spec T (j.val+1) j.isLt z
  have hmin := (rep z y).mp (hz y)
  let K := (2:ℚ)^n * T.weight j / 4
  have hK : 0 ≤ K := by unfold K; have := T.positive j; positivity
  have each (i : Fin n) :
      term T y i - term T z i ≤ K - (if i = j then term T z j else 0) := by
    by_cases hij : i ≤ j
    · have hi := (small i (Nat.lt_succ_of_le hij)).trans
        (div_le_div_of_nonneg_right (chain T i j hij) (by norm_num))
      change term T y i ≤ K at hi
      have h0 : 0 ≤ term T z i := mul_nonneg (T.positive i).le (sq_nonneg _)
      split
      · next eq => subst i; exact sub_le_sub hi le_rfl
      · linarith
    · have hj : j < i := lt_of_not_ge hij
      have h : term T y i = term T z i := by
        rw [term, term, show y i = z i from keep i hj,
          T.suffix i y z (fun a ha => keep a (hj.trans ha))]
      rw [h, sub_self, ite_eq_right hj.ne', sub_zero]
      exact hK
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at sum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at sum
  have bound : ((z j : ℚ) - T.center j z)^2 ≤ (n : ℚ) * 2^n / 4 := by
    apply (mul_le_mul_iff_right₀ (T.positive j)).mp
    have h : term T z j ≤ (n : ℚ)*K := by linarith only [sum, hmin]
    exact h.trans_eq (by unfold K; ring)
  have err := abs_le.mp (abs_sub_round (T.center j z))
  have slack : 0 ≤ (n : ℚ) * 2^n := by positivity
  have both : |(z j : ℚ) - round (T.center j z)| ≤ (radius n : ℚ) := by
    simp only [radius, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [abs_le]
    constructor
    · nlinarith only [err.1, bound, slack, sq_nonneg ((z j : ℚ) - T.center j z + 1)]
    · nlinarith only [err.2, bound, slack, sq_nonneg ((z j : ℚ) - T.center j z - 1)]
  exact_mod_cast both

/-- Enumerate the first k coefficients, keeping the suffix in z. Children
are ordered by increasing signed offset. -/
def enumerateWith (R : ℕ → ℕ) : ℕ → Coeff n → List (Coeff n)
  | 0, z => [z]
  | k+1, z =>
    if hk : k < n then
      let i : Fin n := ⟨k, hk⟩
      let a := round (T.center i z)
      (List.range (2*R k + 1)).flatMap fun (r : ℕ) =>
        enumerateWith R k (Function.update z i (a + (r : ℤ) - R k))
    else []

private theorem flat_size {α β : Type*} (xs : List α) (f : α → List β)
    (m : ℕ) (h : ∀ x, (f x).length = m) :
    (xs.flatMap f).length = xs.length * m := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.flatMap_cons, List.length_append, h, ih, List.length_cons,
      Nat.succ_mul, Nat.add_comm m]

theorem length_with (R : ℕ → ℕ) (k : ℕ) (hk : k ≤ n) (z : Coeff n) :
    (enumerateWith T R k z).length = ∏ j ∈ Finset.range k, (2*R j + 1) := by
  induction k generalizing z with
  | zero => simp [enumerateWith]
  | succ k ih =>
    rw [enumerateWith, dite_eq_left (show k < n from hk)]
    rw [flat_size _ _ (∏ j ∈ Finset.range k, (2*R j + 1)) (fun _ => ih (by omega) _),
      List.length_range, Finset.prod_range_succ, Nat.mul_comm]

/-- Once a suffix agrees with the optimum, its next coordinate occurs in
the enumerated interval. No common initial nearest-plane radius is used. -/
theorem contains_with (R : ℕ → ℕ) {z : Coeff n}
    (hz : ∀ i : Fin n, |z i - round (T.center i z)| ≤ (R i.val : ℤ))
    (k : ℕ) (hk : k ≤ n) (y : Coeff n) (hy : ∀ i : Fin n, k ≤ i.val → y i = z i) :
    z ∈ enumerateWith T R k y := by
  induction k generalizing y with
  | zero =>
    have eq : y = z := funext fun i => hy i (Nat.zero_le _)
    simp [enumerateWith, eq]
  | succ k ih =>
    let i : Fin n := ⟨k, hk⟩
    have he : T.center i y = T.center i z := T.suffix i y z (fun j h => hy j h)
    have h : -(R k : ℤ) ≤ z i - round (T.center i z) ∧
        z i - round (T.center i z) ≤ (R k : ℤ) := abs_le.mp (hz i)
    let r := (z i - round (T.center i z) + (R k : ℤ)).toNat
    have hr : r < 2 * R k + 1 := by unfold r; omega
    rw [enumerateWith, dite_eq_left (show k < n from hk)]
    refine List.mem_flatMap.mpr ⟨r, List.mem_range.mpr hr, ih (by omega) _ ?_⟩
    intro j hj
    by_cases eq : j = i
    · subst j
      change Function.update y i (round (T.center i y) + (r : ℤ) - (R k : ℤ)) i = z i
      rw [Function.update_self, he]
      unfold r
      omega
    · rw [Function.update_of_ne eq]
      exact hy j (by have hne : j.val ≠ k := fun h' => eq (Fin.ext h'); omega)

/-- Full enumeration followed by the same original-distance selector. The
empty case is unreachable under the contract, including at rank zero. -/
def solveWith (R : ℕ → ℕ) : Option (Coeff n) :=
  match enumerateWith T R n 0 with
  | [] => none
  | a :: xs => some (best B t a xs)

theorem solve_with (R : ℕ → ℕ)
    (bound : ∀ z, Closest B t z → ∀ i : Fin n, |z i - round (T.center i z)| ≤ (R i.val : ℤ)) :
    (enumerateWith T R n 0).length = (∏ j ∈ Finset.range n, (2*R j + 1)) ∧
    (∀ z, Closest B t z → z ∈ enumerateWith T R n 0) ∧
    ∃ a, solveWith T B t R = some a ∧ Closest B t a := by
  have cover (z) (hz : Closest B t z) :=
    contains_with T R (bound z hz) n le_rfl 0 (fun i hi => False.elim (i.isLt.not_ge hi))
  refine ⟨length_with T R n le_rfl 0, cover, ?_⟩
  obtain ⟨z, hz⟩ := exists_closest B t
  have hm := cover z hz
  unfold solveWith
  cases he : enumerateWith T R n 0 with
  | nil => rw [he] at hm; contradiction
  | cons x xs =>
    rw [he] at hm
    exact ⟨_, rfl, (closest_iff B t x xs).mpr ⟨z, hm, hz⟩⟩

/-- The original constant-radius interface. -/
def enumerate := enumerateWith T (fun _ => radius n)

theorem enumerate_length (k : ℕ) (hk : k ≤ n) (z : Coeff n) :
    (enumerate T k z).length = (2*radius n + 1)^k := by
  simp only [enumerate, length_with T _ k hk, Finset.prod_const, Finset.card_range]

theorem enumerate_contains (rep : Represents T B t) {z : Coeff n} (hz : Closest B t z)
    (k : ℕ) (hk : k ≤ n) (y : Coeff n) (hy : ∀ i : Fin n, k ≤ i.val → y i = z i) :
    z ∈ enumerate T k y :=
  contains_with T (fun _ => radius n) (coordinate_bound T B t rep hz) k hk y hy

def solve := solveWith T B t (fun _ => radius n)

theorem solve_spec (rep : Represents T B t) :
    (enumerate T n 0).length = (2*radius n+1)^n ∧
    (∀ z, Closest B t z → z ∈ enumerate T n 0) ∧
    ∃ a, solve T B t = some a ∧ Closest B t a :=
  ⟨enumerate_length T n le_rfl 0, (solve_with T B t (fun _ => radius n)
    (fun _ hz => coordinate_bound T B t rep hz)).2⟩

/-- Rank zero has a unique coefficient vector for every target. -/
theorem rank_zero (A : Matrix (Fin m) (Fin 0) ℚ) :
    Closest A t 0 := fun z => by rw [Subsingleton.elim z 0]

section One
variable (A : Matrix (Fin m) (Fin 1) ℚ)

def colSq : ℚ := ∑ i, (A i 0)^2

theorem colSq_pos (ha : ∃ i, A i 0 ≠ 0) : 0 < colSq A := by
  obtain ⟨i, hi⟩ := ha
  exact (sq_pos_of_ne_zero hi).trans_le (Finset.single_le_sum
    (f := fun j => (A j 0)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

def axis (ha : ∃ i, A i 0 ≠ 0) : Triangular 1 where
  weight _ := colSq A
  center _ _ := (∑ i, A i 0 * t i) / colSq A
  positive _ := colSq_pos A ha
  adjacent i j h := by omega
  suffix _ _ _ _ := rfl

private theorem axis_expansion (z : Coeff 1) :
    squared A t z = colSq A * (z 0 : ℚ)^2 - 2 * (∑ i, A i 0 * t i) * z 0 +
      ∑ i, (t i)^2 := by
  simp only [squared, colSq, Fin.sum_univ_one, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem axis_represents (ha : ∃ i, A i 0 ≠ 0) : Represents (axis t A ha) A t := by
  intro x y
  have pos := colSq_pos A ha
  have eq (z : Coeff 1) :
      squared A t z = (∑ i, term (axis t A ha) z i) +
        ((∑ i, (t i)^2) - (∑ i, A i 0 * t i)^2 / colSq A) := by
    rw [axis_expansion, Fin.sum_univ_one]
    simp only [term, axis]
    field_simp
    ring
  rw [eq x, eq y, add_le_add_iff_right]

/-- Fully instantiated in rank one, with a target that need not lie in
the line. The denominator and center are rational. -/
theorem rank_one (ha : ∃ i, A i 0 ≠ 0) :
    ∃ z, solve (axis t A ha) A t = some z ∧ Closest A t z :=
  (solve_spec _ _ _ (axis_represents t A ha)).2.2

end One
end CVP.SmallRank
