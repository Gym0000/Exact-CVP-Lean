module

public import CVP.PairAlgebra
public import CVP.PairStream
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic

/-!
# Deterministic comparison of the first-pair and full-product rules

Keep the earliest record at each key on each side. The ordered-list
description here is a reference for counting. The online rule emits in
completion order. The comparison charges each missing edge to another
occurrence with the same key on at least one of its two sides.
-/

@[expose] public section
namespace CVP.PairMoments
open scoped ENNReal

variable {α κ : Type*} [DecidableEq κ] (key : α → κ)

/-- First occurrences in their original side order. -/
def firsts : List α → List α
  | [] => []
  | a :: xs => a :: (firsts xs).filter (fun b => decide (key b ≠ key a))

theorem firsts_sub (xs : List α) : (firsts key xs).Sublist xs := by
  induction xs with
  | nil => exact .slnil
  | cons a xs ih => exact (List.filter_sublist.trans ih).cons_cons a

theorem firsts_distinct (xs : List α) : ((firsts key xs).map key).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    rw [firsts, List.map_cons, List.nodup_cons]
    refine ⟨?_, ih.sublist (List.filter_sublist.map _)⟩
    rintro h
    obtain ⟨b, hb, eq⟩ := List.mem_map.mp h
    exact of_decide_eq_true (List.mem_filter.mp hb).2 eq

def bucket (k : κ) (xs : List α) := xs.filter (fun a => decide (key a = k))

theorem bucket_firsts (k : κ) (xs : List α) :
    bucket key k (firsts key xs) = (bucket key k xs).take 1 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : key a = k
    · simp [bucket, firsts, List.filter_filter, h]
    · have aux : (fun b => decide (key b = k) && decide (key b ≠ key a)) =
          (fun b => decide (key b = k)) := by
        funext b
        by_cases e : key b = k <;> simp [e, Ne.symm h]
      simp only [bucket, firsts, List.filter_cons, h, decide_false, Bool.false_eq_true,
        ↓reduceIte, List.filter_filter, aux] at ih ⊢
      exact ih

def equalKeys (a b : α) : ℝ≥0∞ := if key a = key b then 1 else 0

/-- Directed collision count. The order specifies which occurrence
is the original endpoint and which only witnesses a conflict. -/
theorem firsts_loss (xs : List α) (f : α → ℝ≥0∞) :
    total xs f ≤ total (firsts key xs) f +
      off xs (fun a b => f a * equalKeys key a b) := by
  induction xs with
  | nil => simp [firsts, off]
  | cons a xs ih =>
    let loss := fun x => f x * equalKeys key x a
    have partition : total (firsts key xs) f =
        total ((firsts key xs).filter fun x => decide (key x ≠ key a)) f +
          total (firsts key xs) loss := by
      rw [total_filter, ← total_add]
      apply congrArg (total _)
      funext x
      by_cases h : key x = key a <;> simp [loss, equalKeys, h]
    rw [total_cons, firsts, total_cons, off]
    rw [partition] at ih
    refine (add_le_add le_rfl ih).trans ?_
    have incr := total_sublist (firsts_sub key xs) loss
    have third : total (firsts key xs) loss ≤
        total xs (fun b => f a * equalKeys key a b) + total xs loss := incr.trans le_add_self
    refine (add_le_add le_rfl (add_le_add (add_le_add le_rfl third) le_rfl)).trans_eq ?_
    unfold loss
    ac_rfl

/-- Compare the two thinned sides. Each same-key pair of occurrences
is counted by a factorial moment on just the conflicting side. -/
theorem two_losses (xs ys : List α) (f : α → α → ℝ≥0∞) :
    edges xs ys f ≤ edges (firsts key xs) (firsts key ys) f +
      leftFork xs ys (fun a b c => f a b * equalKeys key b c) +
      rightFork xs ys (fun a b c => f a c * equalKeys key a b) := by
  have h₁ : edges xs ys f ≤ edges (firsts key xs) ys f +
      rightFork xs ys (fun a b c => f a c * equalKeys key a b) := by
    simp only [edges, rightFork, total_mul]
    exact firsts_loss key xs _
  apply h₁.trans
  apply add_le_add_left
  have h₂ := total_mono (firsts key xs) (fun x _ => firsts_loss key ys (f x))
  rw [total_add] at h₂
  exact h₂.trans (add_le_add le_rfl (total_sublist (firsts_sub key xs) _))

/-- All edges and the first pair at each key, expressed only for analysis. -/
def matching (xs ys : List α) :=
  (xs.product ys).filter fun e => decide (key e.1 = key e.2)

def kept (xs ys : List α) := matching key (firsts key xs) (firsts key ys)

def mask (f : α × α → ℝ≥0∞) (x y : α) := if key x = key y then f (x,y) else 0

theorem total_matching (xs ys : List α) (f : α × α → ℝ≥0∞) :
    total (matching key xs ys) f = edges xs ys (mask key f) := by
  rw [matching, total_filter]
  exact total_product xs ys (mask key f)

/-- No pair of different outputs from a middle group shares an endpoint.
Compare with *all* edges using distinct occurrences on both sides. -/
theorem kept_second (xs ys : List α) (g : α × α → α × α → ℝ≥0∞) :
    off (kept key xs ys) g ≤
      disjointEdges xs ys (fun a b c d =>
        if key a = key b ∧ key c = key d then g (a,b) (c,d) else 0) := by
  let F := fun a b c d => if key a = key b ∧ key c = key d then g (a,b) (c,d) else 0
  rw [kept, matching, off_filter]
  have decomp := off_product (firsts key xs) (firsts key ys) F
  refine decomp.trans_le ?_
  have left : leftFork (firsts key xs) (firsts key ys) (fun a b c => F a b a c) = 0 := by
    have z (a : α) : off (firsts key ys) (fun b c => F a b a c) = 0 := by
      apply off_distinct key (firsts_distinct key ys)
      intro b c ne
      exact ite_eq_right (fun h => ne (h.1.symm.trans h.2))
    simp only [leftFork, z, total, List.map_const', List.sum_replicate, smul_zero]
  have right : rightFork (firsts key xs) (firsts key ys) (fun a c b => F a b c b) = 0 := by
    apply off_distinct key (firsts_distinct key xs)
    intro a c ne
    have z : (fun b => F a b c b) = fun _ => 0 :=
      funext fun _ => ite_eq_right (fun h => ne (h.1.trans h.2.symm))
    simp [z, total]
  rw [left, right, add_zero, add_zero]
  exact (off_sublist (firsts_sub key xs) _).trans
    (off_mono xs (fun _ _ _ _ => off_sublist (firsts_sub key ys) _))

end CVP.PairMoments
