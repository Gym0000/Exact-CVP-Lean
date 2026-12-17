import ExactCVP.ReleaseTwiceScale

/-!
# Indexed rectangles with independent representatives

Each midpoint and each half-difference keeps its own ordered source pair.
All three lengths may differ. Indices and values may repeat.
-/

namespace CVPRelease.Twice

open Spec CVPBase.Distance
open CVP.Checks.AVW.Vectors (TripleIndex)

/-- Original coefficients retained at the three sets of indices. -/
structure Tables (n u v w : ℕ) where
  midPair : Fin u → Coeff n × Coeff n
  diffPair : Fin v → Coeff n × Coeff n
  other : Fin w → Coeff n
  hu : 0 < u
  hv : 0 < v
  hw : 0 < w

namespace Tables

variable {m n u v w T : ℕ} (R : Tables n u v w) (C : Cleared m n) (h : Coeff n)

/-- A common label is required across the full Cartesian product. -/
def Compatible : Prop :=
  ∀ i j, label (R.midPair i).1 (R.midPair i).2 = label (R.diffPair j).1 (R.diffPair j).2

theorem compatible_iff : R.Compatible ↔ ∃ d : Coeff n,
    (∀ i, label (R.midPair i).1 (R.midPair i).2 = d) ∧
    (∀ j, label (R.diffPair j).1 (R.diffPair j).2 = d) := by
  constructor
  · intro e
    let i : Fin u := ⟨0, R.hu⟩
    let j : Fin v := ⟨0, R.hv⟩
    exact ⟨_, fun k => e k j, fun l => (e i l).symm.trans (e i j)⟩
  · rintro ⟨d, hw, hz⟩ i j
    exact (hw i).trans (hz j).symm

def wRows : Split.IntTable u m :=
  fun i => C.W' h (R.midPair i).1 (R.midPair i).2

def zRows : Split.IntTable v m :=
  fun j => C.Z' (R.diffPair j).1 (R.diffPair j).2

def vRows : Split.IntTable w m := fun k => C.V' h (R.other k)

def input : Split.IntInput u v w m :=
  ⟨R.wRows C h, R.zRows C, R.vRows C h, R.hu, R.hv, R.hw⟩

def decode (p : TripleIndex u v w) : Coeff n :=
  recover h (R.midPair p.1).1 (R.midPair p.1).2
    (R.diffPair p.2.1).1 (R.diffPair p.2.1).2 (R.other p.2.2)

/-- The operational path uses the integer search directly. -/
def search (B : Basis m n) (t t₁ t₂ : Fin m → ℚ) (hT : 0 < T) : Split.Search u v w T :=
  let A := prepare B t t₁ t₂
  Split.integer (R.wRows A h) (R.zRows A) (R.vRows A h) R.hu R.hv R.hw hT

variable (B : Basis m n) {t t₁ t₂ : Fin m → ℚ}

/-- The witness is only a premise of correctness. It is never supplied to the search. -/
def Represents (t : Fin m → ℚ) : Prop :=
  ∃ p, Nearest B t (R.decode h p)

/-- A common ordered pair suffices, including when the two indices differ. -/
theorem represents_of_pair (i : Fin u) (j : Fin v) (k : Fin w)
    (same : R.midPair i = R.diffPair j)
    (near : Nearest B t ((R.midPair i).1 + R.other k + h)) : R.Represents h B t := by
  refine ⟨(i,j,k), ?_⟩
  simpa only [decode, ← same, recover_self] using near

theorem decode_residual (sum : t₁ + t₂ = t) (e : R.Compatible) (p : TripleIndex u v w) :
    W B t₁ h (R.midPair p.1).1 (R.midPair p.1).2 +
      Z B t₁ h (R.diffPair p.2.1).1 (R.diffPair p.2.1).2 + V B t₂ h (R.other p.2.2) =
    CVP.FixedMoves.residual B t (R.decode h p) :=
  recombine B h sum (e _ _) _

/-- An equality of geometric vectors suffices even with redundant columns
or independently deduplicated midpoint and half-difference tables. -/
theorem represents_of_residual (sum : t₁ + t₂ = t) (e : R.Compatible)
    (p : TripleIndex u v w) {z : Coeff n} (near : Nearest B t z)
    (rep : W B t₁ h (R.midPair p.1).1 (R.midPair p.1).2 +
        Z B t₁ h (R.diffPair p.2.1).1 (R.diffPair p.2.1).2 + V B t₂ h (R.other p.2.2) =
      CVP.FixedMoves.residual B t z) : R.Represents h B t := by
  rw [R.decode_residual h B sum e] at rep
  have dist := congrArg (fun x : CVP.FixedMoves.Ambient m => ‖x‖ ^ 2) rep
  rw [CVP.FixedMoves.norm_residual_sq, CVP.FixedMoves.norm_residual_sq] at dist
  refine ⟨p, fun y => ?_⟩
  rw [Rat.cast_injective (α := ℝ) dist]
  exact near y

theorem cost_key (place : Placement t t₁ t₂) (e : R.Compatible) (p : TripleIndex u v w) :
    (R.input (prepare B t t₁ t₂) h).cost p = 4 * key B t (R.decode h p) := by
  rw [Split.IntInput.cost_eq]
  exact score_key B h place (e p.1 p.2.1) (R.other p.2.2)

theorem cost_squared (place : Placement t t₁ t₂) (e : R.Compatible) (p : TripleIndex u v w) :
    ((R.input (prepare B t t₁ t₂) h).cost p : ℚ) =
      (2 * (denominator B t : ℚ)) ^ 2 * squared B t (R.decode h p) := by
  rw [Split.IntInput.cost_eq]
  exact score_squared B h place (e p.1 p.2.1) (R.other p.2.2)

theorem cost_le_iff (place : Placement t t₁ t₂) (e : R.Compatible)
    (p q : TripleIndex u v w) :
    (R.input (prepare B t t₁ t₂) h).cost p ≤ (R.input (prepare B t t₁ t₂) h).cost q ↔
      squared B t (R.decode h p) ≤ squared B t (R.decode h q) := by
  rw [R.cost_key h B place e, R.cost_key h B place e,
    mul_le_mul_iff_right₀ (by decide : (0 : ℤ) < 4), key_le_iff]

/-- No particular representative of a tied minimum is required. -/
theorem optimal_iff_nearest (place : Placement t t₁ t₂) (e : R.Compatible)
    (hit : R.Represents h B t) (p : TripleIndex u v w) :
    (R.input (prepare B t t₁ t₂) h).Optimal p ↔ Nearest B t (R.decode h p) := by
  obtain ⟨q, best⟩ := hit
  constructor
  · intro ok y
    exact ((R.cost_le_iff h B place e p q).mp (ok q)).trans (best y)
  · intro near r
    exact (R.cost_le_iff h B place e p r).mpr (near _)

theorem key_squared (place : Placement t t₁ t₂) (e : R.Compatible) (hT : 0 < T)
    (p : TripleIndex u v w) :
    ((R.search h B t t₁ t₂ hT).key p : ℚ) =
      (2 * (denominator B t : ℚ)) ^ 2 * squared B t (R.decode h p) :=
  R.cost_squared h B place e p

#print axioms wRows
#print axioms zRows
#print axioms vRows
#print axioms input
#print axioms decode
#print axioms search
#print axioms compatible_iff
#print axioms represents_of_pair
#print axioms represents_of_residual
#print axioms cost_key
#print axioms cost_squared
#print axioms cost_le_iff
#print axioms optimal_iff_nearest
#print axioms key_squared

end Tables
end CVPRelease.Twice
