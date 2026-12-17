import ExactCVP.ReleaseDenseCoeff
import ExactCVP.ReleaseActualTags
import ExactCVP.ReleaseCleanList

/-!
# Search on two coefficient lists

The sparse scan visits pairs in list order. In the dense branch the first
call receives the target on the left and the second receives it on the
right. Both calls finish before the final comparison. No geometric data
or test of either perimeter enters the program.
-/

namespace CVPRelease.Orient

open Spec CVP.Parameters CVPBase.Distance

variable {p n : ℕ}

/-- All pair sums, retaining repeated occurrences and the original order. -/
def pairSums (h : Coeff n) (xs ys : List (Coeff n)) : List (Coeff n) :=
  (xs.product ys).map fun e => e.1 + e.2 + h

/-- Keep the first present minimizer of the original score. Only two
missing replies cause the default coefficient to be used. -/
def combine (B : Basis p n) (t : Fin p → ℚ) :
    Option (Coeff n) → Option (Coeff n) → Coeff n
  | none, none => fun _ => 0
  | some x, none => x
  | none, some y => y
  | some x, some y => if Tiny.score B t y < Tiny.score B t x then y else x

/-- The length test is inclusive. On its sparse side no effects are run.
On its dense side each order requests its own tape from the same source.
The constant function with value `Tiny.zeroQ` is the exact zero target. -/
def program {M : Type → Type} [Monad M] {p n : ℕ} (c : CVP.Parameters.Schedule)
    (B : Spec.Basis p n) (t : Fin p → ℚ) (w : Fin n → Bool)
    (xs ys : List (Spec.Coeff n)) (bits : ∀ l, M (Fin l → Bool))
    (draw : DenseCoeff.Interpreter n M) : M (Spec.Coeff n) :=
  let h := ActualTags.bitLift w
  if xs.length * ys.length * Nat.pow 2 (hot c n) ≤ Nat.pow 2 n then
    pure (CleanList.choose B t (pairSums h xs ys))
  else do
    let a ← DenseCoeff.runWith c B t t (fun _ => Tiny.zeroQ) h xs ys bits draw
    let b ← DenseCoeff.runWith c B t (fun _ => Tiny.zeroQ) t h ys xs bits draw
    pure (combine B t a b)

/-- Uniform bit tapes and one fixed interpreter for all signed calls. -/
noncomputable def law (c : Schedule) (B : Basis p n) (t : Fin p → ℚ) (w : Fin n → Bool)
    (xs ys : List (Coeff n)) (Z : LinftySVP.Algorithm.Program) (T : ℕ → ℕ) : PMF (Coeff n) :=
  program c B t w xs ys (fun l => CVP.Poisson.uniform (Fin l → Bool))
    (DenseCoeff.interpret n Z T)

variable {h z : Coeff n} {xs ys : List (Coeff n)}

theorem mem_pairSums :
    z ∈ pairSums h xs ys ↔ ∃ x ∈ xs, ∃ y ∈ ys, x + y + h = z := by
  rw [pairSums, List.mem_map]
  constructor
  · rintro ⟨⟨x, y⟩, hxy, rfl⟩
    exact ⟨x, (List.mem_product.mp hxy).1, y, (List.mem_product.mp hxy).2, rfl⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨(x, y), List.mem_product.mpr ⟨hx, hy⟩, rfl⟩

theorem length_pairSums (h : Coeff n) (xs ys : List (Coeff n)) :
    (pairSums h xs ys).length = xs.length * ys.length := by
  rw [pairSums, List.length_map]
  exact List.length_product xs ys

variable (B : Basis p n) (t : Fin p → ℚ)

/-- This also specifies which coefficient wins when the two scores tie. -/
theorem combine_some (x y : Coeff n) :
    combine B t (some x) (some y) =
      if squared B t y < squared B t x then y else x := by
  rw [combine, Tiny.score_eq, Tiny.score_eq]

theorem combine_tie (x y : Coeff n) (eq : squared B t x = squared B t y) :
    combine B t (some x) (some y) = x := by
  rw [combine_some, eq, ite_eq_right (lt_irrefl _)]

theorem combine_missing (x : Coeff n) :
    combine B t (some x) none = x ∧ combine B t none (some x) = x ∧
      combine B t none none = 0 :=
  ⟨rfl, rfl, rfl⟩

/-- Exact success criterion, including a possible nearest zero on double failure. -/
theorem combine_nearest_iff (a b : Option (Coeff n)) :
    Nearest B t (combine B t a b) ↔
      (∃ z, a = some z ∧ Nearest B t z) ∨ (∃ z, b = some z ∧ Nearest B t z) ∨
      (a = none ∧ b = none ∧ Nearest B t 0) := by
  cases a with
  | none =>
    cases b with
    | none =>
      change Nearest B t 0 ↔ _
      simp only [reduceCtorEq, false_and, exists_false, false_or, true_and]
    | some y => simp [combine]
  | some x =>
    cases b with
    | none => simp [combine]
    | some y =>
      rw [combine_some]
      simp only [Option.some.injEq, exists_eq_left', reduceCtorEq, false_and, or_false]
      split
      · rename_i lt
        exact ⟨Or.inr, fun h => h.elim (fun hx z => lt.le.trans (hx z)) id⟩
      · rename_i ge
        exact ⟨Or.inl, fun h => h.elim id (fun hy z => (le_of_not_gt ge).trans (hy z))⟩

section Execution

variable {M : Type → Type} [Monad M] (c : Schedule) (w : Fin n → Bool)
    (bits : ∀ l, M (Fin l → Bool)) (draw : DenseCoeff.Interpreter n M)

theorem program_sparse (small : xs.length * ys.length * 2 ^ hot c n ≤ 2 ^ n) :
    program c B t w xs ys bits draw =
      pure (CleanList.choose B t (pairSums (ActualTags.bitLift w) xs ys)) :=
  ite_eq_left small

/-- Either empty input bypasses both sources of effects, at every rank. -/
theorem program_empty (empty : xs = [] ∨ ys = []) :
    program c B t w xs ys bits draw = pure 0 := by
  have zero : xs.length * ys.length = 0 := by rcases empty with rfl | rfl <;> simp
  have small : xs.length * ys.length * 2 ^ hot c n ≤ 2 ^ n := by
    rw [zero, zero_mul]
    exact Nat.zero_le _
  have nil := List.length_eq_zero_iff.mp ((length_pairSums (ActualTags.bitLift w) xs ys).trans zero)
  rw [program_sparse B t c w bits draw small, nil, CleanList.choose_nil]

/-- The sparse output is the first minimum in product order. This applies
to arbitrary nonempty inputs, including ties and repeated coefficients. -/
theorem program_sparse_first (small : xs.length * ys.length * 2 ^ hot c n ≤ 2 ^ n)
    (hx : 0 < xs.length) (hy : 0 < ys.length) :
    let rows := pairSums (ActualTags.bitLift w) xs ys
    ∃ z i, program c B t w xs ys bits draw = pure z ∧ rows[i]? = some z ∧
      ∀ (j : ℕ) (y : Coeff n), rows[j]? = some y →
        squared B t z ≤ squared B t y ∧ (squared B t z = squared B t y → i ≤ j) := by
  intro rows
  have pos : 0 < rows.length := (length_pairSums _ xs ys).symm ▸ Nat.mul_pos hx hy
  obtain ⟨i, hi, first⟩ := (CleanList.choose_first B t (List.ne_nil_of_length_pos pos)).2
  exact ⟨_, i, program_sparse B t c w bits draw small, hi, first⟩

theorem program_dense (large : 2 ^ n < xs.length * ys.length * 2 ^ hot c n) :
    program c B t w xs ys bits draw = (do
      let a ← DenseCoeff.runWith c B t t 0 (ActualTags.bitLift w) xs ys bits draw
      let b ← DenseCoeff.runWith c B t 0 t (ActualTags.bitLift w) ys xs bits draw
      pure (combine B t a b)) :=
  ite_eq_right (not_le.mpr large)

end Execution

#print axioms pairSums
#print axioms combine
#print axioms program
#print axioms law
#print axioms mem_pairSums
#print axioms length_pairSums
#print axioms combine_some
#print axioms combine_tie
#print axioms combine_missing
#print axioms combine_nearest_iff
#print axioms program_sparse
#print axioms program_empty
#print axioms program_sparse_first
#print axioms program_dense

end CVPRelease.Orient
