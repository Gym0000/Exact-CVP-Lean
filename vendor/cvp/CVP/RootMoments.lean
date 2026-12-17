module

public import CVP.PairMoments
import Mathlib.Tactic.Ring

/-!
# One independent left/right pair of streams

Four contributions to the second moment of the root edge count are
distinguished by shared *occurrences*. The mass bound on the partners
of one end is only needed for successful edges at the root.
-/

@[expose] public section
noncomputable section
namespace CVP.PairMoments
open scoped ENNReal

variable {α β : Type*}
    {p : PMF (List α)} {q : PMF (List β)} {μ : α → ℝ≥0∞} {ν : β → ℝ≥0∞}
    {l r : ℝ≥0∞}

theorem avg_edges (p : List α → ℝ≥0∞) (q : List β → ℝ≥0∞) (f : α → β → ℝ≥0∞) :
    tensor p q (fun xs ys => edges xs ys f) =
      avg p fun xs => total xs (fun x => avg q (fun ys => total ys (f x))) := by
  simp only [tensor, edges, total_avg]

theorem Control.edges_lower (hp : Control p μ l) (hq : Control q ν r) (f : α → β → ℝ≥0∞) :
    l * r * tensor μ ν f ≤ tensor p q (fun xs ys => edges xs ys f) := by
  rw [avg_edges, mul_assoc]
  calc
    _ = l * avg μ (fun a => r * avg ν (f a)) := by rw [avg_const_mul]; rfl
    _ ≤ _ := (mul_le_mul_right (avg_mono μ (fun x => hq.lower (f x))) _).trans (hp.lower _)

theorem Control.edges_upper (hp : Control p μ l) (hq : Control q ν r) (f : α → β → ℝ≥0∞) :
    tensor p q (fun xs ys => edges xs ys f) ≤ tensor μ ν f := by
  rw [avg_edges]
  exact (hp.upper _).trans (avg_mono μ fun x => hq.upper (f x))

def disjointEdges (xs : List α) (ys : List β) (g : α → β → α → β → ℝ≥0∞) :=
  off xs fun a b => off ys (fun c d => g a c b d)

def four (μ : α → ℝ≥0∞) (ν : β → ℝ≥0∞) (g : α → β → α → β → ℝ≥0∞) :=
  tensor μ ν (fun a c => tensor μ ν (g a c))

theorem Control.disjoint_upper (hp : Control p μ l) (hq : Control q ν r)
    (g : α → β → α → β → ℝ≥0∞) :
    tensor p q (fun xs ys => disjointEdges xs ys g) ≤ four μ ν g := by
  let f := fun a b ys => off ys (fun c d => g a c b d)
  calc
    _ = avg p (fun xs => off xs (fun a b => avg q (f a b))) := by
      simp only [tensor, off_avg, disjointEdges, f]
    _ ≤ tensor μ μ (fun a b => avg q (f a b)) := hp.second _
    _ ≤ tensor μ μ (fun a b => tensor ν ν (fun c d => g a c b d)) :=
      tensor_mono _ _ fun a b => hq.second _
    _ = four μ ν g := by
      unfold four
      exact congrArg (avg μ) (funext fun a =>
        tensor_swap μ ν (fun b c => avg ν (g a c b)))

def leftFork (xs : List α) (ys : List β) (g : α → β → β → ℝ≥0∞) :=
  total xs fun x => off ys (g x)

def rightFork (xs : List α) (ys : List β) (g : α → α → β → ℝ≥0∞) :=
  off xs fun a b => total ys (g a b)

theorem Control.left_upper (hp : Control p μ l) (hq : Control q ν r)
    (g : α → β → β → ℝ≥0∞) :
    tensor p q (fun xs ys => leftFork xs ys g) ≤ avg μ (fun x => tensor ν ν (g x)) := by
  calc
    _ = avg p (fun xs => total xs (fun x => avg q (fun ys => off ys (g x)))) := by
      simp only [tensor, total_avg, leftFork]
    _ ≤ _ := (hp.upper _).trans (avg_mono μ (fun x => hq.second (g x)))

theorem Control.right_upper (hp : Control p μ l) (hq : Control q ν r)
    (g : α → α → β → ℝ≥0∞) :
    tensor p q (fun xs ys => rightFork xs ys g) ≤
      avg ν (fun y => tensor μ μ (fun a b => g a b y)) := by
  calc
    _ = avg p (fun xs => off xs (fun a b => avg q (fun ys => total ys (g a b)))) := by
      simp only [tensor, off_avg, rightFork]
    _ ≤ tensor μ μ (fun a b => avg ν (g a b)) :=
      (hp.second _).trans (tensor_mono _ _ (fun a b => hq.upper (g a b)))
    _ = _ := by
      have h (a : α) := tensor_swap μ ν (g a)
      simp only [tensor] at h ⊢
      simp_rw [h]
      exact tensor_swap μ ν (fun a y => avg μ (fun b => g a b y))

theorem square_edges (xs : List α) (ys : List β) (f : α → β → ℝ≥0∞) :
    (edges xs ys f)^2 =
      disjointEdges xs ys (fun a c b d => f a c * f b d) +
      rightFork xs ys (fun a b c => f a c * f b c) +
      leftFork xs ys (fun a c d => f a c * f a d) +
      edges xs ys (fun a c => f a c * f a c) := by
  simp only [sq, edges, disjointEdges, rightFork, leftFork, total_total, off_add, total_add]
  ac_rfl

theorem avg_mono_on (p : α → ℝ≥0∞) {f g : α → ℝ≥0∞}
    (h : ∀ a, p a ≠ 0 → f a ≤ g a) : avg p f ≤ avg p g := by
  unfold avg
  apply tsum_le_tsum
  intro a
  change p a * f a ≤ p a * g a
  by_cases he : p a = 0
  · simp [he]
  exact mul_le_mul_right (h a he) _

/-- Both one-ended contributions may use just the successful partner mass. -/
theorem Control.root_second (hp : Control p μ l) (hq : Control q ν r)
    (f : α → β → ℝ≥0∞) (bit : ∀ a b, f a b * f a b = f a b)
    (Q : ℝ≥0∞) (left : ∀ a, μ a ≠ 0 → avg ν (f a) ≤ Q)
    (right : ∀ b, ν b ≠ 0 → avg μ (fun a => f a b) ≤ Q) :
    let z := tensor μ ν f
    tensor p q (fun xs ys => (edges xs ys f)^2) ≤ z^2 + (1 + 2*Q)*z := by
  intro z
  have h₀ : four μ ν (fun a c b d => f a c * f b d) = z * z := by
    simp only [four, tensor, avg_const_mul, avg_mul, z]
  have h₁ : avg μ (fun a => tensor ν ν (fun c d => f a c * f a d)) ≤ z * Q := by
    simp only [tensor, avg_const_mul, avg_mul, z]
    rw [← avg_mul]
    exact avg_mono_on _ fun a h => mul_le_mul_right (left a h) _
  have h₂ : avg ν (fun c => tensor μ μ (fun a b => f a c * f b c)) ≤ z * Q := by
    unfold z
    rw [tensor_swap]
    simp only [tensor, avg_const_mul, avg_mul]
    rw [← avg_mul]
    exact avg_mono_on _ fun c h => mul_le_mul_right (right c h) _
  simp_rw [square_edges, bit]
  rw [tensor_add, tensor_add, tensor_add]
  refine (add_le_add (add_le_add (add_le_add
    ((hp.disjoint_upper hq _).trans_eq h₀)
    ((hp.right_upper hq _).trans h₂))
    ((hp.left_upper hq _).trans h₁)) (hp.edges_upper hq f)).trans_eq ?_
  unfold z
  ring

end CVP.PairMoments
