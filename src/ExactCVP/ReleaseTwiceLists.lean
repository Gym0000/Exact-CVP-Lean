import ExactCVP.ReleaseTwiceTables

/-!
# From the list bridge to integer parity groups

The targets for the upstream list theorem are shifted by minus half the
image of h. For a specified pair label, filtering original coefficients
by their digits gives exactly the geometric group for independent columns.
The list operations are reference computations, without a cost claim.
-/

namespace CVPRelease.Twice

open Spec CVP.FixedMoves CVP.ListCard
open CVP.Recombination (tag)

variable {m n : ℕ} (B : Basis m n) (s : Fin m → ℚ) (h : Coeff n)

/-- Geometric target for the list bridge. The integer program works directly with the original input. -/
noncomputable def shifted : Fin m → ℚ := fun i =>
  s i - B.mulVec (fun j => (h j : ℚ)) i / 2

theorem X_residual (a : Coeff n) :
    X B s h a = CVP.FixedMoves.residual B (shifted B s h) a := by
  apply PiLp.ext
  intro i
  simp only [X, CVP.FixedMoves.residual, shifted, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul, point, Matrix.mulVec, dotProduct,
    Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat]
  ring

theorem mem_shifted {xs : List (Coeff n)} {x : Ambient m} :
    x ∈ residuals B (shifted B s h) xs ↔ ∃ a ∈ xs, X B s h a = x := by
  simp only [mem_residuals, X_residual]

abbrev Pair (n : ℕ) := Coeff n × Coeff n

/-- Filter a list of ordered source pairs using only integer digits. -/
def selectPairs (ps : List (Pair n)) (d : Coeff n) : List (Pair n) :=
  ps.filter fun p => (List.finRange n).all fun j => decide (label p.1 p.2 j = d j)

theorem mem_selectPairs {ps : List (Pair n)} {d : Coeff n} {p : Pair n} :
    p ∈ selectPairs ps d ↔ p ∈ ps ∧ label p.1 p.2 = d := by
  simp [selectPairs, List.all_eq_true, funext_iff]

/-- Reference enumeration of one group from a source list. -/
def pairs (xs : List (Coeff n)) (d : Coeff n) :=
  selectPairs (xs ×ˢ xs) d

theorem mem_pairs {xs : List (Coeff n)} {d : Coeff n} {a b : Coeff n} :
    (a,b) ∈ pairs xs d ↔ a ∈ xs ∧ b ∈ xs ∧ label a b = d := by
  rw [pairs, mem_selectPairs, List.mem_product, and_assoc]

noncomputable section

open scoped Classical

/-- The geometric label of the seed pair. Only its digits are used by the filter. -/
def groupTag (a a' : Coeff n) := tag (groupOf B) (X B s h a) (X B s h a')

variable {xs : List (Coeff n)} {a a' : Coeff n} {x : Ambient m}

theorem mem_group_iff (ind : LinearIndependent ℚ B.col) {y : Ambient m} :
    (x,y) ∈ CVP.Recombination.group (groupOf B) (residuals B (shifted B s h) xs)
        (groupTag B s h a a') ↔
      ∃ p ∈ pairs xs (label a a'), X B s h p.1 = x ∧ X B s h p.2 = y := by
  rw [CVP.Recombination.mem_group, mem_shifted, mem_shifted]
  constructor
  · rintro ⟨⟨c, hc, rfl⟩, ⟨c', hc', rfl⟩, eq⟩
    exact ⟨(c,c'), mem_pairs.mpr ⟨hc, hc', (tag_eq_iff_label B s h ind).mp eq⟩, rfl, rfl⟩
  · rintro ⟨⟨c,c'⟩, hp, rfl, rfl⟩
    obtain ⟨hc, hc', eq⟩ := mem_pairs.mp hp
    exact ⟨⟨_, hc, rfl⟩, ⟨_, hc', rfl⟩, tag_eq_of_label B s h eq⟩

theorem mem_W_iff (ind : LinearIndependent ℚ B.col) :
    x ∈ CVP.Recombination.W (groupOf B) (residuals B (shifted B s h) xs)
        (groupTag B s h a a') ↔
      ∃ p ∈ pairs xs (label a a'), W B s h p.1 p.2 = x := by
  rw [CVP.Recombination.W, Finset.mem_image]
  constructor
  · rintro ⟨⟨y,z⟩, hg, rfl⟩
    obtain ⟨p, hp, rfl, rfl⟩ := (mem_group_iff B s h ind).mp hg
    exact ⟨p, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(_, _), (mem_group_iff B s h ind).mpr ⟨p, hp, rfl, rfl⟩, rfl⟩

theorem mem_Z_iff (ind : LinearIndependent ℚ B.col) :
    x ∈ CVP.Recombination.Z (groupOf B) (residuals B (shifted B s h) xs)
        (groupTag B s h a a') ↔
      ∃ p ∈ pairs xs (label a a'), Z B s h p.1 p.2 = x := by
  rw [CVP.Recombination.Z, Finset.mem_image]
  constructor
  · rintro ⟨⟨y,z⟩, hg, rfl⟩
    obtain ⟨p, hp, rfl, rfl⟩ := (mem_group_iff B s h ind).mp hg
    exact ⟨p, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(_, _), (mem_group_iff B s h ind).mpr ⟨p, hp, rfl, rfl⟩, rfl⟩

end

#print axioms selectPairs
#print axioms pairs
#print axioms X_residual
#print axioms mem_group_iff
#print axioms mem_W_iff
#print axioms mem_Z_iff

end CVPRelease.Twice
