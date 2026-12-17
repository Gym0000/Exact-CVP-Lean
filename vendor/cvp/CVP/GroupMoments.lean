module

public import CVP.MomentJoin
import Mathlib.Tactic.Ring

/-!
# A full layer of independent groups

All streams are drawn from a common joint law. Independence of disjoint
groups is deduced from its mass factorization, and is never postulated for
the paired outputs. Reference multiplicities include the number of groups.
-/

@[expose] public section
noncomputable section
namespace CVP.GroupMoments
open PairMoments PairStream
open Poisson (avg_const avg_map avg_pure pair_marginal block_marginal)
open scoped ENNReal

variable {m : ℕ} {α κ : Type*} [DecidableEq κ] (R : Rules α κ)
    {p : PMF (List α)} {μ : α → ℝ≥0∞} {l Q : ℝ≥0∞} {s : PMF (Sides m α)}

def mass (μ : α → ℝ≥0∞) := reference (R.key 0) (fun e => R.combine 0 e.1 e.2) μ μ

def kernel (f : α → ℝ≥0∞) :=
  mask (R.key 0) (fun e => f (R.combine 0 e.1 e.2))

def partners (μ : α → ℝ≥0∞) (f : α → ℝ≥0∞) (Q : ℝ≥0∞) : Prop :=
  (∀ a, μ a ≠ 0 → avg μ (kernel R f a) ≤ Q) ∧
  (∀ b, μ b ≠ 0 → avg μ (fun a => kernel R f a b) ≤ Q)

def one (full : Bool) (i : Fin m) (x : Sides m α) : List α :=
  trial R full (x (i,false)) (x (i,true))

def Factored (s : PMF (Sides m α)) (p : PMF (List α)) :=
  ∀ x, s x = ∏ i, p (x i)

def scaleBy (k : ℕ) (μ : α → ℝ≥0∞) := fun a => (k : ℝ≥0∞) * μ a

theorem scaleBy_succ (k : ℕ) (μ : α → ℝ≥0∞) : scaleBy (k+1) μ = μ + scaleBy k μ := by
  funext a
  simp only [scaleBy, Nat.cast_add, Nat.cast_one, Pi.add_apply, add_mul, one_mul, add_comm]

theorem scaleBy_finite (k : ℕ) (h : FiniteMass μ) : FiniteMass (scaleBy k μ) := by
  unfold FiniteMass scaleBy
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) h

theorem law_one (factor : Factored s p) (full : Bool) (i : Fin m)
    (g : List α → ℝ≥0∞) :
    avg (s.map (one R full i)) g =
      tensor p p (fun xs ys => g (trial R full xs ys)) := by
  rw [avg_map]
  exact pair_marginal p s factor (show (i,false) ≠ (i,true) by simp)
    (fun xs ys => g (trial R full xs ys))

theorem law_append (factor : Factored s p) (full : Bool) (i : Fin m) (js : List (Fin m))
    (fresh : i ∉ js) :
    Appends (s.map (collect R full (i :: js))) (s.map (one R full i)) (s.map (collect R full js)) := by
  let a := Finset.univ.filter (fun d : Digit m => d.1 = i)
  let b := Finset.univ.filter (fun d : Digit m => d.1 ≠ i)
  have disj : Disjoint a b := by
    exact Finset.disjoint_left.mpr fun _ ha hb =>
      (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp ha).2
  have h₁ (x y : Sides m α) (h : ∀ d ∈ a, x d = y d) : one R full i x = one R full i y := by
    rw [one, one, h (i,false) (by simp [a]), h (i,true) (by simp [a])]
  have h₂ (x y : Sides m α) (h : ∀ d ∈ b, x d = y d) :
      collect R full js x = collect R full js y := by
    unfold collect
    apply List.flatMap_congr
    intro j hj
    have ne : j ≠ i := by rintro rfl; contradiction
    rw [h (j,false) (by simp [b, ne]), h (j,true) (by simp [b, ne])]
  intro f
  rw [avg_map]
  exact block_marginal p s factor disj (one R full i) (collect R full js) h₁ h₂
    (fun xs ys => f (xs ++ ys))

theorem law_all (factor : Factored s p) (full : Bool)
    (test : PMF (List α) → (α → ℝ≥0∞) → Prop)
    (base : test (PMF.pure []) 0)
    (single : ∀ i : Fin m, test (s.map (one R full i)) (mass R μ))
    (add : ∀ {x y z : PMF (List α)} {a b}, test x a → test y b → Appends z x y →
      test z (a+b)) :
    test (s.map (collect R full (List.finRange m))) (scaleBy m (mass R μ)) := by
  suffices aux : ∀ js : List (Fin m), js.Nodup →
      test (s.map (collect R full js)) (scaleBy js.length (mass R μ)) by
    simpa only [List.length_finRange] using aux _ (List.nodup_finRange m)
  intro js nd
  induction js with
  | nil =>
    have h : s.map (collect R full []) = PMF.pure [] := by
      change s.map (fun _ => ([] : List α)) = _
      exact PMF.map_const ..
    rw [h, show scaleBy ([].length) (mass R μ) = 0 by funext a; simp [scaleBy]]
    exact base
  | cons i js ih =>
    rw [List.nodup_cons] at nd
    rw [List.length_cons, scaleBy_succ]
    exact add (single i) (ih nd.2) (law_append R factor full i js nd.1)

theorem middle_groups (factor : Factored s p)
    (hp : Control p μ l) (hm : FiniteMass μ)
    (small : PartnerBound (R.key 0) μ Q) (hq : Q ≠ ∞)
    {lo : ℝ≥0∞} (recurrence : lo + 2*Q ≤ l*l) :
    Control (s.map (collect R false (List.finRange m))) (scaleBy m (mass R μ)) lo := by
  apply law_all R factor false (fun x a => Control x a lo)
  · refine ⟨fun f => ?_, fun f => ?_, fun g => ?_⟩ <;>
      simp [ off, tensor, avg, PMF.pure_apply]
  · intro i
    have j : Paired (R.key 0) (fun e => R.combine 0 e.1 e.2) (s.map (one R false i)) p p :=
      ⟨fun f => law_one R factor false i (fun zs => total zs f),
       fun g => law_one R factor false i (fun zs => off zs g)⟩
    exact hp.middle _ _ hp j hm hm small small hq recurrence
  · exact fun hx hy law => hx.join hy law

theorem root_groups (factor : Factored s p) (hp : Control p μ l)
    (f : α → ℝ≥0∞) (bit : ∀ a, f a * f a = f a) (small : partners R μ f Q) :
    Root (s.map (collect R true (List.finRange m))) (scaleBy m (mass R μ)) (l^2) Q f := by
  apply law_all R factor true (fun x a => Root x a (l^2) Q f)
  · refine ⟨⟨fun g => ?_, fun g => ?_⟩, ?_⟩ <;> simp [ avg, PMF.pure_apply]
  · intro i
    have he (g : α → ℝ≥0∞) (xs ys : List α) :
        total (trial R true xs ys) g = edges xs ys (kernel R g) := by
      rw [trial, total_map, total_matching]; rfl
    have hb (a b) : kernel R f a b * kernel R f a b = kernel R f a b := by
      unfold kernel mask
      split <;> simp [bit]
    refine ⟨⟨fun g => ?_, fun g => ?_⟩, ?_⟩
    · rw [law_one R factor, mass, reference_avg, sq]
      simp only [he]
      exact hp.edges_lower hp (kernel R g)
    · rw [law_one R factor, mass, reference_avg]
      simp only [he]
      exact hp.edges_upper hp (kernel R g)
    · rw [law_one R factor, mass, reference_avg]
      simp only [he]
      exact hp.root_second hp _ hb Q small.1 small.2
  · exact fun hx hy law => hx.join hy law

end CVP.GroupMoments
