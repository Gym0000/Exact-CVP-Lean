module

public import CVP.RootMoments

/-!
# Ordered-pair counting identities for shared endpoints

All formulas count list positions. In particular two equal entries at
different positions contribute the off-diagonal term.
-/

@[expose] public section
noncomputable section
namespace CVP.PairMoments
open scoped ENNReal

variable {α β : Type*}

theorem total_sublist {xs ys : List α} (sub : xs.Sublist ys) (f : α → ℝ≥0∞) :
    total xs f ≤ total ys f := (sub.map f).sum_le_sum (fun _ _ => zero_le)

theorem off_sublist {xs ys : List α} (sub : xs.Sublist ys) (f : α → α → ℝ≥0∞) :
    off xs f ≤ off ys f := by
  induction sub with
  | slnil => exact le_rfl
  | cons a _ ih => exact ih.trans (le_add_self)
  | cons_cons a sub ih =>
    exact add_le_add (add_le_add (total_sublist sub _) (total_sublist sub _)) ih

theorem off_perm {xs ys : List α} (perm : xs.Perm ys) (g : α → α → ℝ≥0∞) :
    off xs g = off ys g := by
  induction perm with
  | nil => rfl
  | cons a perm ih =>
    rw [off, off, ih, total, total, total, total, (perm.map _).sum_eq, (perm.map _).sum_eq]
  | swap a b xs => simp only [off, total_cons]; ac_rfl
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem total_flatMap (ys : List β) (k : β → List α) (f : α → ℝ≥0∞) :
    total (ys.flatMap k) f = total ys (fun y => total (k y) f) := by
  induction ys with
  | nil => rfl
  | cons y ys ih => rw [List.flatMap_cons, total_append, ih, total_cons]

theorem off_flatMap (xs : List α) (k : α → List β) (g : β → β → ℝ≥0∞) :
    off (xs.flatMap k) g = off xs (fun x y => edges (k x) (k y) g) +
      total xs (fun x => off (k x) g) := by
  induction xs with
  | nil => simp [off]
  | cons x xs ih =>
    have pull (f : β → β → ℝ≥0∞) :
        edges (k x) (xs.flatMap k) f = total xs (fun y => edges (k x) (k y) f) := by
      rw [edges_swap]
      unfold edges
      rw [total_flatMap]
      exact congrArg (total xs) (funext fun y => edges_swap (k y) (k x) (fun u v => f v u))
    rw [List.flatMap_cons, off_append, ih, pull, off, total_cons]
    have hlast : edges (k x) (xs.flatMap k) (fun a b => g b a) =
        total xs (fun y => edges (k y) (k x) g) := by
      rw [pull]
      exact congrArg (total xs) (funext fun y => edges_swap (k x) (k y) (fun a b => g b a))
    rw [hlast]
    ac_rfl

/-- Distinct edges either have no common endpoint or exactly one.
This is valid before imposing a key or a success predicate. -/
theorem off_product (xs : List α) (ys : List β) (g : α → β → α → β → ℝ≥0∞) :
    off (xs.product ys) (fun e e' => g e.1 e.2 e'.1 e'.2) =
      disjointEdges xs ys g +
      rightFork xs ys (fun a b c => g a c b c) +
      leftFork xs ys (fun a c d => g a c a d) := by
  rw [List.product, off_flatMap]
  simp only [edges, total_map, off_map, disjointEdges, rightFork, leftFork]
  have e (x y : α) :
      total ys (fun a => total ys (g x a y)) =
      off ys (fun a b => g x a y b) + total ys (fun a => g x a y a) :=
    edges_split ys (fun a b => g x a y b)
  simp_rw [e, off_add]

theorem total_filter (xs : List α) (p : α → Prop) [DecidablePred p] (f : α → ℝ≥0∞) :
    total (xs.filter fun a => decide (p a)) f = total xs (fun a => if p a then f a else 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases h : p x <;> simp [h, ih]

theorem off_filter (xs : List α) (p : α → Prop) [DecidablePred p] (g : α → α → ℝ≥0∞) :
    off (xs.filter fun a => decide (p a)) g =
      off xs (fun a b => if p a ∧ p b then g a b else 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : p x
    · simp [h, off, ih, total_filter]
    · have nil : total xs (fun _ => 0) = 0 := by simp [total]
      simp [h, off, ih, nil]

theorem off_zero (xs : List α) : off xs (fun _ _ => 0) = 0 := by
  induction xs <;> simp_all [off, total]

theorem off_distinct {κ : Type*} (k : α → κ) {xs : List α} (hd : (xs.map k).Nodup)
    (g : α → α → ℝ≥0∞) (h : ∀ a b, k a ≠ k b → g a b = 0) :
    off xs g = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons, List.nodup_cons] at hd
    have hn (x) (hx : x ∈ xs) : k a ≠ k x :=
      fun eq => hd.1 (List.mem_map.mpr ⟨x, hx, eq.symm⟩)
    have eq1 : total xs (g a) = 0 := by
      refine le_antisymm ?_ zero_le
      have hh := total_mono xs (f := g a) (g := fun _ => 0)
        (fun x hx => (h a x (hn x hx)).le)
      simpa [total] using hh
    have eq2 : total xs (fun b => g b a) = 0 := by
      refine le_antisymm ?_ zero_le
      have hh := total_mono xs (f := fun b => g b a) (g := fun _ => 0)
        (fun x hx => (h x a (hn x hx).symm).le)
      simpa [total] using hh
    rw [off, eq1, eq2, ih hd.2, add_zero, add_zero]

end CVP.PairMoments
