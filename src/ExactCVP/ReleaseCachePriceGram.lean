import ExactCVP.ReleaseLayerCache
import ExactCVP.ReleaseSpineBudget
import ExactCVP.ReleaseLinkRate
import ExactCVP.ReleaseInputBounds
import ExactCVP.ReleaseHotSetup
import ExactCVP.ReleaseJoinEnvelope

/-!
# Widths from the packed source alone

The numerical estimates also apply to singular integer matrices. Up to the
first dependent column we use the determinant bound on a shorter matrix.
A zero pivot then clears all later residuals in the actual integer update.
No rational representation or rank test is needed for this part.
-/

namespace CVPRelease.CachePrice

open GramCore (Data Column basis run dot step)
open GramRebase (cache)
open LinftySVP.Algorithm (bits)
open ScaledWeights (basisBits)
open PickScan (Fraction)

variable {m n k b w : ℕ} {X : Data m n} {y : Column m} {D : ℤ} {p : Fraction}

/-- The maximum actually used by the layer agrees with pointwise smallness,
including the empty matrix and empty target. -/
theorem basisBits_iff : basisBits X y ≤ w ↔ GramRAM.Small w X y := by
  constructor
  · exact (ScaledWeights.basis_small X y).widen
  intro h
  apply max_le
  · apply Prefix.costBits_le_iff.mpr
    intro a ha
    obtain ⟨v, hv, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact Nat.size_le.mp (h.1 j i)
  · apply Prefix.costBits_le_iff.mpr
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact Nat.size_le.mp (h.2 i)

/-- Only sizes of data at the caller's interface. -/
structure Sizes (b : ℕ) (X : Data m n) (y : Column m) (D : ℤ) : Prop where
  rows : m ≤ b
  rank : n ≤ b
  packed : basisBits X y ≤ b
  scale : bits D ≤ b

/-- Widths of the two signed words before any rational simplification. -/
structure Raw (b : ℕ) (p : Fraction) : Prop where
  num : bits p.num ≤ b
  den : bits p.den ≤ b

theorem Sizes.mono (h : Sizes b X y D) (hb : b ≤ w) : Sizes w X y D :=
  ⟨h.rows.trans hb, h.rank.trans hb, h.packed.trans hb, h.scale.trans hb⟩

theorem Raw.mono (h : Raw b p) (hb : b ≤ w) : Raw w p :=
  ⟨h.num.trans hb, h.den.trans hb⟩

def initial (X : Data m n) (hk : k ≤ n) : Data m k := fun i => X (i.castLE hk)

/-- Until the cut, the pivots agree with a run on the prefix alone.
Any unconsumed column (including the extra target at n) can be made
the target of that smaller run. -/
theorem prefix_run (X : Data m n) (y : Column m) (hk : k ≤ n)
    {j l : ℕ} (hj : k ≤ j) (hl : l ≤ k) :
    let s := run X y l
    let u := run (initial X hk) (GramRAM.column X y j) l
    s.denom = u.denom ∧ (∀ i : Fin k, s.cols (i.castLE hk) = u.cols i) ∧
      GramRAM.column s.cols s.target j = u.target := by
  induction l with
  | zero => exact ⟨rfl, fun _ => rfl, rfl⟩
  | succ l ih =>
    let i : Fin k := ⟨l,hl⟩
    obtain ⟨den, cols, target⟩ := ih (Nat.le_of_lt hl)
    have eq : run X y (l+1) = step X y (i.castLE hk) (run X y l) := GramCore.run_succ X y (i.castLE hk)
    have sub (v : Column m) : run (initial X hk) v (l+1) =
        step (initial X hk) v i (run (initial X hk) v l) := GramCore.run_succ _ v i
    rw [eq, sub]
    dsimp only [step]
    refine ⟨congrArg (fun v => dot v (X (i.castLE hk))) (cols i), ?_, ?_⟩
    · intro a
      have iff : i.castLE hk < a.castLE hk ↔ i < a := Iff.rfl
      simp only [iff, cols, den, initial]
    · unfold GramRAM.column at target cols den ⊢
      by_cases h : j < n
      · have lt : i.castLE hk < (⟨j,h⟩ : Fin n) := i.isLt.trans_le hj
        simp only [dite_eq_left h, ite_eq_left lt, cols, den] at target ⊢
        rw [target]
        rfl
      · simp only [dite_eq_right h, cols, den] at target ⊢
        rw [target]
        rfl

theorem clears (X : Data m n) (y : Column m) (i : Fin n)
    (hz : (run X y i.val).cols i = 0) :
    let s := run X y (i.val+1)
    s.denom = 0 ∧ s.target = 0 ∧ ∀ j, i < j → s.cols j = 0 := by
  rw [GramCore.run_succ]
  have z (x : Column m) : dot 0 x = 0 := by simp [GramCore.dot_eq]
  dsimp only [step]
  rw [hz, z]
  refine ⟨rfl, ?_, fun j hj => ?_⟩
  all_goals
    funext r
    simp [*, GramCore.project, GramCore.blend]

/-- After the first dependence the remaining columns vanish, even with
Lean's total division operation and zero denominators. -/
theorem regular_or_zero (X : Data m n) (y : Column m) (hk : k ≤ n) :
    LinearIndependent ℚ (basis (initial X hk)).col ∨
    ((run X y k).denom = 0 ∧ (run X y k).target = 0 ∧
      ∀ j : Fin n, k ≤ j.val → (run X y k).cols j = 0) := by
  induction k with
  | zero => exact .inl linearIndependent_empty_type
  | succ k ih =>
    let i : Fin n := ⟨k,hk⟩
    by_cases nz : (run X y k).cols i = 0
    · exact .inr (clears X y i nz)
    obtain ind | zero := ih i.isLt.le
    · left
      apply linearIndependent_finSucc'.mpr
      refine ⟨ind, fun mem => nz ?_⟩
      have eq := (prefix_run X y i.isLt.le (j := k) le_rfl le_rfl).2.2
      simp only [GramRAM.column, dite_eq_left (show k < n from hk)] at eq
      refine eq.trans ((GramInteger.full_target_zero_iff ind (X i)).mpr ?_)
      rw [CVPBase.rationalSpan_columnLattice]
      exact mem
    · exact (nz (zero.2.2 i le_rfl)).elim

#print axioms basisBits_iff
#print axioms prefix_run
#print axioms regular_or_zero

end CVPRelease.CachePrice
