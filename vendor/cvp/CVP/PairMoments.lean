module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Data.List.ProdSigma
import Mathlib.Tactic.Ring

/-!
# Nonnegative first and factorial moments of ordered records

The second sum removes equal positions, never equal values. Arbitrary
nonnegative test functions allow a bucket key, an output map or a
success indicator to be inserted before any summation. The laws on
lists are not required to have finite support.
-/

@[expose] public section
noncomputable section
namespace CVP.PairMoments
open scoped ENNReal

variable {α β γ : Type*}

/-- Integration against an unnormalized mass function. -/
def avg (p : α → ℝ≥0∞) (f : α → ℝ≥0∞) := ∑' a, p a * f a

def total (xs : List α) (f : α → ℝ≥0∞) := (xs.map f).sum

/-- Ordered pairs of distinct occurrences, including equal sample values. -/
def off : List α → (α → α → ℝ≥0∞) → ℝ≥0∞
  | [], _ => 0
  | a :: xs, g => total xs (g a) + total xs (fun b => g b a) + off xs g

def tensor (p : α → ℝ≥0∞) (q : β → ℝ≥0∞) (f : α → β → ℝ≥0∞) :=
  avg p fun x => avg q (f x)

def edges (xs : List α) (ys : List β) (f : α → β → ℝ≥0∞) :=
  total xs fun x => total ys (f x)

theorem avg_mono (p : α → ℝ≥0∞) {f g : α → ℝ≥0∞} (h : ∀ a, f a ≤ g a) :
    avg p f ≤ avg p g :=
  tsum_le_tsum (f := fun a => p a * f a) (g := fun a => p a * g a)
    fun a => mul_le_mul_right (h a) _

theorem avg_add (p f g : α → ℝ≥0∞) :
    avg p (fun x => f x + g x) = avg p f + avg p g := by
  simp only [avg, mul_add, tsum_add]

theorem avg_mul (p f : α → ℝ≥0∞) (c : ℝ≥0∞) :
    avg p (fun x => f x * c) = avg p f * c := by
  simp only [avg, ← mul_assoc, ENNReal.tsum_mul_right]

theorem avg_const_mul (p f : α → ℝ≥0∞) (c : ℝ≥0∞) :
    avg p (fun x => c * f x) = c * avg p f := by
  simp_rw [mul_comm c, avg_mul]

theorem tensor_swap (p : α → ℝ≥0∞) (q : β → ℝ≥0∞) (f : α → β → ℝ≥0∞) :
    tensor p q f = tensor q p (fun y x => f x y) := by
  simp only [tensor, avg, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  exact tsum_congr fun y => tsum_congr fun x => mul_left_comm ..

theorem tensor_mono (p : α → ℝ≥0∞) (q : β → ℝ≥0∞) {f g : α → β → ℝ≥0∞}
    (h : ∀ x y, f x y ≤ g x y) : tensor p q f ≤ tensor p q g :=
  avg_mono p fun x => avg_mono q (h x)

theorem tensor_add (p : α → ℝ≥0∞) (q : β → ℝ≥0∞) (f g : α → β → ℝ≥0∞) :
    tensor p q (fun x y => f x y + g x y) = tensor p q f + tensor p q g := by
  simp only [tensor, avg_add]

theorem tensor_const_mul (p : α → ℝ≥0∞) (q : β → ℝ≥0∞) (f : α → β → ℝ≥0∞)
    (c : ℝ≥0∞) :
    tensor p q (fun x y => c * f x y) = c * tensor p q f := by
  simp only [tensor, avg_const_mul]

@[simp] theorem total_nil (f : α → ℝ≥0∞) : total [] f = 0 := rfl
@[simp] theorem total_cons (xs : List α) (x : α) (f : α → ℝ≥0∞) :
    total (x :: xs) f = f x + total xs f := by simp [total]

theorem total_mono (xs : List α) {f g : α → ℝ≥0∞} (h : ∀ a ∈ xs, f a ≤ g a) :
    total xs f ≤ total xs g := List.sum_le_sum h

theorem total_add (xs : List α) (f g : α → ℝ≥0∞) :
    total xs (fun a => f a + g a) = total xs f + total xs g := List.sum_map_add

theorem total_mul (xs : List α) (f : α → ℝ≥0∞) (c : ℝ≥0∞) :
    total xs (fun a => f a * c) = total xs f * c := List.sum_map_mul_right xs f c

theorem total_const_mul (xs : List α) (f : α → ℝ≥0∞) (c : ℝ≥0∞) :
    total xs (fun a => c * f a) = c * total xs f := List.sum_map_mul_left xs f c

theorem total_map (xs : List α) (g : α → β) (f : β → ℝ≥0∞) :
    total (xs.map g) f = total xs (fun a => f (g a)) := by
  simp [total, Function.comp_def]

theorem total_append (xs ys : List α) (f : α → ℝ≥0∞) :
    total (xs ++ ys) f = total xs f + total ys f := by simp [total]

theorem total_avg (xs : List α) (p : β → ℝ≥0∞) (f : α → β → ℝ≥0∞) :
    total xs (fun x => avg p (f x)) = avg p (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [avg]
  | cons a xs ih => simp only [total_cons, avg_add, ih]

theorem off_avg (xs : List α) (p : β → ℝ≥0∞) (g : α → α → β → ℝ≥0∞) :
    off xs (fun x x' => avg p (g x x')) =
      avg p (fun y => off xs (fun x x' => g x x' y)) := by
  induction xs with
  | nil => simp [off, avg]
  | cons a xs ih => simp only [off, total_avg, avg_add, ih]

theorem off_mono (xs : List α) {f g : α → α → ℝ≥0∞}
    (h : ∀ x ∈ xs, ∀ y ∈ xs, f x y ≤ g x y) : off xs f ≤ off xs g := by
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih =>
    simp only [List.mem_cons] at h
    exact add_le_add (add_le_add
      (total_mono xs (fun x hx => h a (.inl rfl) x (.inr hx)))
      (total_mono xs (fun x hx => h x (.inr hx) a (.inl rfl))))
      (ih (fun x hx y hy => h x (.inr hx) y (.inr hy)))

theorem off_add (xs : List α) (f g : α → α → ℝ≥0∞) :
    off xs (fun a b => f a b + g a b) = off xs f + off xs g := by
  induction xs with
  | nil => simp [off]
  | cons a xs ih => simp only [off, total_add, ih]; ac_rfl

theorem off_map (xs : List α) (g : α → β) (f : β → β → ℝ≥0∞) :
    off (xs.map g) f = off xs (fun a b => f (g a) (g b)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons, off, total_map, ih]

theorem off_append (xs ys : List α) (g : α → α → ℝ≥0∞) :
    off (xs ++ ys) g = off xs g + off ys g + edges xs ys g +
      edges xs ys (fun x y => g y x) := by
  induction xs with
  | nil => simp [off, edges]
  | cons a xs ih =>
    simp only [List.cons_append, off, total_append, ih, edges, total_cons]
    ac_rfl

theorem edges_swap (xs : List α) (ys : List β) (f : α → β → ℝ≥0∞) :
    edges xs ys f = edges ys xs (fun y x => f x y) := by
  induction xs with
  | nil => simp [edges, total]
  | cons a xs ih =>
    simp only [edges, total_cons, total_add] at ih ⊢
    rw [ih]

theorem edges_split (xs : List α) (f : α → α → ℝ≥0∞) :
    edges xs xs f = off xs f + total xs (fun a => f a a) := by
  induction xs with
  | nil => simp [edges, off]
  | cons a xs ih =>
    simp only [edges, total_cons, total_add, off] at ih ⊢
    rw [ih]
    ac_rfl

theorem total_product (xs : List α) (ys : List β) (g : α → β → ℝ≥0∞) :
    total (xs.product ys) (fun e => g e.1 e.2) = edges xs ys g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change total (ys.map (Prod.mk a) ++ xs.product ys) _ = _
    rw [total_append, total_map, ih]
    exact (total_cons xs a (fun x => total ys (g x))).symm

theorem total_total (xs : List α) (f g : α → ℝ≥0∞) :
    total xs f * total xs g =
      off xs (fun a b => f a * g b) + total xs (fun x => f x * g x) := by
  rw [← edges_split]
  simp only [edges, total_const_mul, total_mul]

/-- Test-form first and second factorial moment bounds. A lower factor
is used instead of subtracting extended nonnegative expectations. -/
structure Control (p : PMF (List α)) (μ : α → ℝ≥0∞) (lo : ℝ≥0∞) : Prop where
  lower : ∀ f, lo * avg μ f ≤ avg p (fun xs => total xs f)
  upper : ∀ f, avg p (fun xs => total xs f) ≤ avg μ f
  second : ∀ g, avg p (fun xs => off xs g) ≤ tensor μ μ g

end CVP.PairMoments
