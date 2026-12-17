import ExactCVP.ReleaseFront
import ExactCVP.ReleaseCover
import ExactCVP.ReleaseRationalChart

/-!
# Exact selection of integer coefficient rows

The reference uses the last occurrence of each entire integer tuple. The
quadratic list implementation of deduplication has no unit-cost assumption.
Only the proofs interpret rational squared distances in the ambient space.
-/

namespace CVPRelease.TableRows

open CVP.IntegerAveraging CVP.FixedMoves CVP.ListCard
open RationalChart
open scoped Matrix

variable {p m : ℕ}

/-- Sum the squared residuals in the original row space, including any
component of the target outside the column span. -/
def score (A : Matrix (Fin p) (Fin m) ℚ) (t : Fin p → ℚ) (z : Vec m) : ℚ :=
  Exact.sum p fun i =>
    let r := Exact.sub (Exact.point A z i) (t i)
    Exact.mul r r

/-- The input scale is already squared. The cubic factor uses the original rank. -/
def margin (n₀ : ℕ) (qSq : ℚ) : ℚ :=
  Exact.mul (Exact.integer (Nat.pow n₀ 3)) qSq

/-- Test all coordinates by comparing their ordered lists of signed integers. -/
def distinct (xs : List (Vec m)) : List (Vec m) :=
  xs.pwFilter (fun x y => List.ofFn x ≠ List.ofFn y)

/-- Compute the least observed rational score, using no fallback for an empty list. -/
def minimum (s : Vec m → ℚ) (xs : List (Vec m)) : Option ℚ :=
  Cover.observedMin s xs

/-- One global minimum and one closed cutoff after combining all trees. -/
def select (s : Vec m → ℚ) (δ : ℚ) (xs : List (Vec m)) : List (Vec m) :=
  let ys := distinct xs
  match minimum s ys with
  | none => []
  | some a =>
    let bound := Exact.add a δ
    ys.filter fun z => decide (s z ≤ bound)

theorem score_eq (A : Matrix (Fin p) (Fin m) ℚ) (t : Fin p → ℚ) (z : Vec m) :
    score A t z = CVPBase.Distance.squared A t z := by
  simp only [score, Exact.sum_eq, Exact.sub_eq, Exact.point_eq, Exact.mul_eq,
    CVPBase.Distance.squared, Matrix.mulVec, dotProduct, sq]

theorem score_cast (A : Matrix (Fin p) (Fin m) ℚ) (t : Fin p → ℚ)
    (b : groupOf A ≃+ Vec m) (hb : ∀ z, (b.symm z : Ambient p) = point A z)
    (z : Vec m) :
    (score A t z : ℝ) = Cover.score (groupOf A) (Front.target t) (b.symm z) := by
  rw [score_eq, ← norm_residual_sq, Cover.score, hb, add_comm, ← sub_eq_add_neg]
  rfl

theorem margin_eq (n₀ : ℕ) (qSq : ℚ) : margin n₀ qSq = (n₀ : ℚ) ^ 3 * qSq := by
  rw [margin, Exact.mul_eq, Exact.integer_eq, Nat.pow_eq, Int.cast_natCast, Nat.cast_pow]

theorem margin_cast {q : ℝ} {qSq : ℚ} (hsq : (qSq : ℝ) = q ^ 2) (n₀ : ℕ) :
    (margin n₀ qSq : ℝ) = (n₀ : ℝ) ^ 3 * q ^ 2 := by
  rw [margin_eq, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, hsq]

private theorem pwFilter_eq {α : Type} {r s : α → α → Prop}
    [dr : DecidableRel r] [ds : DecidableRel s] (h : r = s) (xs : List α) :
    xs.pwFilter r = xs.pwFilter s := by
  subst s
  rw [Subsingleton.elim ds dr]

/-- The concrete test implements ordinary equality deduplication, including
in rank zero. A decision procedure on function equality is needed only here. -/
theorem distinct_eq (xs : List (Vec m)) : distinct xs = xs.dedup := by
  apply pwFilter_eq
  funext x y
  exact propext (not_congr List.ofFn_inj)

@[simp] theorem mem_distinct {xs : List (Vec m)} {z : Vec m} :
    z ∈ distinct xs ↔ z ∈ xs := by
  rw [distinct_eq, List.mem_dedup]

theorem distinct_nodup (xs : List (Vec m)) : (distinct xs).Nodup := by
  rw [distinct_eq]
  exact List.nodup_dedup _

variable (s : Vec m → ℚ) (δ : ℚ) (xs : List (Vec m))

theorem minimum_eq_none : minimum s xs = none ↔ xs = [] := by
  rw [minimum, Cover.observedMin, List.min?_eq_none_iff, List.map_eq_nil_iff]

theorem minimum_eq_some {a : ℚ} :
    minimum s xs = some a ↔ (∃ z ∈ xs, s z = a) ∧ ∀ z ∈ xs, a ≤ s z :=
  Cover.observedMin_eq_some s xs

/-- Dropping duplicate observations cannot change the minimum. -/
@[simp] theorem minimum_distinct : minimum s (distinct xs) = minimum s xs := by
  cases h : minimum s xs with
  | none =>
    rw [minimum_eq_none] at h
    subst xs
    rfl
  | some a =>
    rw [minimum_eq_some] at h ⊢
    simpa only [mem_distinct] using h

@[simp] theorem select_nil : select s δ [] = [] := rfl

theorem select_sublist : (select s δ xs).Sublist xs := by
  unfold select
  dsimp only
  split
  · exact List.nil_sublist _
  · exact List.filter_sublist.trans (show (distinct xs).Sublist xs by
      rw [distinct_eq]
      exact List.dedup_sublist _)

theorem select_nodup : (select s δ xs).Nodup := by
  unfold select
  dsimp only
  split
  · exact List.nodup_nil
  · exact (distinct_nodup xs).filter _

/-- Characterization against the minimum on the input with multiplicities. -/
theorem mem_select (z : Vec m) :
    z ∈ select s δ xs ↔ z ∈ xs ∧ ∃ a, minimum s xs = some a ∧ s z ≤ a + δ := by
  simp only [select, minimum_distinct]
  cases minimum s xs <;> simp [Exact.add_eq]

/-- Equivalent comparison against every observed row, even for an empty input. -/
theorem mem_select_iff (z : Vec m) :
    z ∈ select s δ xs ↔ z ∈ xs ∧ ∀ y ∈ xs, s z ≤ s y + δ := by
  rw [mem_select]
  constructor
  · rintro ⟨hz, a, ha, hc⟩
    exact ⟨hz, fun y hy =>
      hc.trans (add_le_add_left (((minimum_eq_some s xs).mp ha).2 y hy) _)⟩
  · rintro ⟨hz, hc⟩
    cases h : minimum s xs with
    | none => exact False.elim (List.not_mem_nil ((minimum_eq_none s xs).mp h ▸ hz))
    | some a =>
      obtain ⟨y, hy, rfl⟩ := ((minimum_eq_some s xs).mp h).1
      exact ⟨hz, _, rfl, hc y hy⟩

theorem select_keeps_ties {x y : Vec m} (hx : x ∈ select s δ xs)
    (hy : y ∈ xs) (he : s y = s x) : y ∈ select s δ xs := by
  rw [mem_select] at hx ⊢
  rw [he]
  exact ⟨hy, hx.2⟩

/-- A nonnegative tolerance always keeps every observed minimizer. -/
theorem select_eq_nil_iff (hδ : 0 ≤ δ) : select s δ xs = [] ↔ xs = [] := by
  constructor
  · intro he
    cases h : minimum s xs with
    | none => exact (minimum_eq_none s xs).mp h
    | some a =>
      obtain ⟨z, hz, rfl⟩ := ((minimum_eq_some s xs).mp h).1
      have keep := (mem_select s δ xs z).mpr ⟨hz, _, h, le_add_of_nonneg_right hδ⟩
      rw [he] at keep
      exact False.elim (List.not_mem_nil keep)
  · rintro rfl
    rfl

#print axioms score
#print axioms margin
#print axioms distinct
#print axioms minimum
#print axioms select
#print axioms score_eq
#print axioms score_cast
#print axioms margin_eq
#print axioms margin_cast
#print axioms pwFilter_eq
#print axioms distinct_eq
#print axioms mem_distinct
#print axioms distinct_nodup
#print axioms minimum_eq_none
#print axioms minimum_eq_some
#print axioms minimum_distinct
#print axioms select_nil
#print axioms select_sublist
#print axioms select_nodup
#print axioms mem_select
#print axioms mem_select_iff
#print axioms select_keeps_ties
#print axioms select_eq_nil_iff

end CVPRelease.TableRows
