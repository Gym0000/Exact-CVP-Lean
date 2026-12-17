module

public import CVP.PairedBags
import Mathlib.Tactic.Ring

/-!
# Combining independent groups

All bounds are on the actual ordering of the list delivered by a group.
Only its first and second moments are invariant under reordering.
The construction separates independence of different groups from
dependence of occurrences within one group.
-/

@[expose] public section
noncomputable section
namespace CVP.PairMoments
open scoped ENNReal
open CVP.Poisson (avg_map avg_const avg_bind avg_pure)

variable {α : Type*} {p q h : PMF (List α)} {μ ν : α → ℝ≥0∞} {l Q : ℝ≥0∞}

structure Bounds (p : PMF (List α)) (μ : α → ℝ≥0∞) (l : ℝ≥0∞) : Prop where
  lower : ∀ f, l * avg μ f ≤ avg p (fun xs => total xs f)
  upper : ∀ f, avg p (fun xs => total xs f) ≤ avg μ f

theorem Control.bounds (hp : Control p μ l) : Bounds p μ l := ⟨hp.lower, hp.upper⟩

/-- Separate control of the successful-edge statistic at the root. -/
structure Root (p : PMF (List α)) (μ : α → ℝ≥0∞)
    (l Q : ℝ≥0∞) (f : α → ℝ≥0∞) : Prop extends Bounds p μ l where
  second : avg p (fun xs => (total xs f)^2) ≤ (avg μ f)^2 + (1+2*Q)*avg μ f

def Appends (h p q : PMF (List α)) : Prop :=
  ∀ f, avg h f = tensor p q (fun xs ys => f (xs ++ ys))

theorem avg_sum (μ ν : α → ℝ≥0∞) (f : α → ℝ≥0∞) :
    avg (μ + ν) f = avg μ f + avg ν f := by
  simp only [avg, Pi.add_apply, add_mul, tsum_add]

theorem tensor_sum (μ ν : α → ℝ≥0∞) (f : α → α → ℝ≥0∞) :
    tensor (μ + ν) (μ + ν) f =
      tensor μ μ f + tensor μ ν f + (tensor ν μ f + tensor ν ν f) := by
  simp only [tensor, avg_sum, avg_add]
  ac_rfl

theorem join_split (join : Appends h p q) (f : α → ℝ≥0∞) :
    avg h (fun xs => total xs f) =
      avg p (fun xs => total xs f) + avg q (fun xs => total xs f) := by
  rw [join]
  simp only [tensor, total_append, avg_add, avg_const]

theorem Bounds.join (hp : Bounds p μ l) (hq : Bounds q ν l) (ind : Appends h p q) :
    Bounds h (μ + ν) l := by
  constructor
  · intro f
    rw [join_split ind, avg_sum, mul_add]
    exact add_le_add (hp.lower _) (hq.lower _)
  · intro f
    rw [join_split ind, avg_sum]
    exact add_le_add (hp.upper _) (hq.upper _)

theorem Bounds.cross (hp : Bounds p μ l) (hq : Bounds q ν l) (f : α → α → ℝ≥0∞) :
    tensor p q (fun xs ys => edges xs ys f) ≤ tensor μ ν f := by
  rw [avg_edges]
  exact (hp.upper _).trans (avg_mono μ fun a => hq.upper (f a))

theorem Control.join (hp : Control p μ l) (hq : Control q ν l) (ind : Appends h p q) :
    Control h (μ + ν) l := by
  have b := hp.bounds.join hq.bounds ind
  refine ⟨b.lower, b.upper, ?_⟩
  intro g
  have cross := hp.edges_upper hq (fun a b => g b a)
  rw [← tensor_swap ν μ g] at cross
  rw [ind, tensor_sum]
  simp only [off_append, tensor_add]
  have first : tensor p q (fun xs _ => off xs g) = avg p (fun xs => off xs g) := by
    simp only [tensor, avg_const]
  have last : tensor p q (fun _ ys => off ys g) = avg q (fun ys => off ys g) := by
    simp only [tensor, avg_const]
  rw [first, last]
  refine (add_le_add (add_le_add (add_le_add (hp.second g) (hq.second g))
    (hp.edges_upper hq g)) cross).trans_eq ?_
  ac_rfl

theorem Root.join {f : α → ℝ≥0∞} (hp : Root p μ l Q f)
    (hq : Root q ν l Q f) (ind : Appends h p q) :
    Root h (μ + ν) l Q f := by
  refine ⟨hp.toBounds.join hq.toBounds ind, ?_⟩
  have split (x y : ℝ≥0∞) : (x+y)^2 = x^2 + y^2 + 2*(x*y) := by ring
  rw [ind, avg_sum]
  simp only [total_append, split, tensor, avg_add, avg_const, avg_const_mul, avg_mul]
  refine (add_le_add (add_le_add hp.second hq.second)
    (mul_le_mul_right (mul_le_mul' (hp.upper f) (hq.upper f)) 2)).trans_eq ?_
  ring

/-- Transfer both statistics through a permutation that may depend on
the actual chronology. This is not equality of the two ordered laws. -/
def SameBags (p q : PMF (List α)) : Prop :=
  (∀ f, avg p (fun xs => total xs f) = avg q (fun xs => total xs f)) ∧
  (∀ g, avg p (fun xs => off xs g) = avg q (fun xs => off xs g)) ∧
  (∀ f, avg p (fun xs => (total xs f)^2) = avg q (fun xs => (total xs f)^2))

theorem avg_support {Ω : Type*} (ρ : PMF Ω) {f g : Ω → ℝ≥0∞}
    (eq : ∀ w ∈ ρ.support, f w = g w) : avg ρ f = avg ρ g := by
  refine tsum_congr fun w => ?_
  by_cases h : w ∈ ρ.support
  · rw [eq w h]
  · rw [(PMF.apply_eq_zero_iff ..).mpr h, zero_mul, zero_mul]

theorem sameBags_map {Ω : Type*} (ρ : PMF Ω) (a b : Ω → List α)
    (same : ∀ w ∈ ρ.support, (a w).Perm (b w)) : SameBags (ρ.map a) (ρ.map b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f; rw [avg_map, avg_map]
    exact avg_support ρ fun w hw => ((same w hw).map f).sum_eq
  · intro g; rw [avg_map, avg_map]
    exact avg_support ρ fun w hw => off_perm (same w hw) g
  · intro f; rw [avg_map, avg_map]
    exact avg_support ρ fun w hw => congrArg (· ^ 2) (((same w hw).map f).sum_eq)

theorem SameBags.control (same : SameBags h p) (hp : Control p μ l) : Control h μ l :=
  ⟨fun f => (hp.lower f).trans_eq (same.1 f).symm,
    fun f => (same.1 f).trans_le (hp.upper f), fun g => (same.2.1 g).trans_le (hp.second g)⟩

theorem SameBags.root {f : α → ℝ≥0∞} (same : SameBags h p) (hp : Root p μ l Q f) :
    Root h μ l Q f :=
  ⟨⟨fun g => (hp.lower g).trans_eq (same.1 g).symm,
    fun g => (same.1 g).trans_le (hp.upper g)⟩, (same.2.2 f).trans_le hp.second⟩

end CVP.PairMoments
