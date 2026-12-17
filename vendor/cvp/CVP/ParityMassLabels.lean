module

public import CVP.ParityMassDiscrete
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Difference labels and simultaneous mass bounds

Subtracting a parity class from a fixed lattice element permutes the
labels. Thus counting near classes and removing the heavy translates on
either side gives a quantitative supply of distinct labels. All cutoffs,
widths and shifts are independent parameters.
-/

@[expose] public section
noncomputable section
namespace CVP.ParityMass.Discrete

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (K : AddSubgroup E) [DiscreteTopology K]
    {s t b : ℝ}

/-- The intrinsic integer rank also equals the dimension of the real span. -/
theorem rank_eq_span :
    rank K = Module.finrank ℝ (Submodule.span ℝ (K : Set E)) := by
  have eq : Submodule.span ℤ (K : Set E) = AddSubgroup.toIntSubmodule K :=
    Submodule.span_eq (AddSubgroup.toIntSubmodule K)
  have hd : DiscreteTopology (Submodule.span ℤ (K : Set E)) := by
    rw [eq]
    exact ‹DiscreteTopology K›
  have h := Real.finrank_eq_int_finrank_of_discrete hd
  rw [Set.finrank, Set.finrank, eq] at h
  exact h.symm

/-- Decompose one lattice point into a canonical digit vector and an
integer vector after division by two. -/
def split (m : K) : Tag K × K :=
  (Equiv.ofBijective _ (representatives K)).symm m

theorem split_eq (m : K) :
    representative K (split K m).1 + (2:ℕ) • (split K m).2 = m :=
  (Equiv.ofBijective _ (representatives K)).apply_symm_apply m

/-- The parity of the difference from a fixed point. -/
def label (m : K) (i : Tag K) : Tag K := (split K (m - representative K i)).1

theorem label_involutive (m : K) : Function.Involutive (label K m) := by
  intro i
  let k := (split K (m - representative K i)).2
  have eq : representative K (label K m i) + (2:ℕ) • k = m - representative K i :=
    split_eq K _
  have h : split K (m - representative K (label K m i)) = (i,k) := by
    apply (representatives K).1
    change representative K (split K _).1 + (2:ℕ) • (split K _).2 =
      representative K i + (2:ℕ) • k
    rw [split_eq]
    have hk : (2:ℕ) • k = m - representative K i - representative K (label K m i) :=
      by rw [← eq, add_sub_cancel_left]
    rw [hk]
    abel
  exact congrArg Prod.fst h

/-- Half-sum and half-difference lie in the two translates named by
the same tag, for every member of the original class. -/
theorem split_pair (x : E) (m : K) (i : Tag K) (k : K) :
    let X := x + (m:E)
    let Y := x + representative K i + (2:ℝ) • (k:E)
    let h := representative K (label K m i)
    ∃ u v : K, (1/2:ℝ) • (X+Y) = halfPoint x h + u ∧
      (1/2:ℝ) • (X-Y) = halfPoint (0 : E) h + v := by
  intro X Y h
  let f := (split K (m - representative K i)).2
  have eq : h + (2:ℕ) • f = m - representative K i := split_eq K _
  have he : (m:E) = (h:E) + ((f:E) + f) + representative K i := by
    have hi : m = h + (2:ℕ) • f + representative K i := by rw [eq, sub_add_cancel]
    simpa only [two_nsmul, AddSubgroup.coe_add] using congrArg (fun z : K => (z:E)) hi
  refine ⟨f + representative K i + k, f-k, ?_, ?_⟩
  all_goals
    dsimp only [X, Y, halfPoint]
    rw [he]
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_sub, zero_add]
    module

open scoped Classical

/-- Difference labels of all classes which contain a near point. -/
def available (x : E) (m : K) (δ : ℝ) : Finset (Tag K) :=
  (near K x δ).image (label K m)

theorem card_available (x : E) (m : K) (δ : ℝ) :
    (available K x m δ).card = (near K x δ).card :=
  Finset.card_image_of_injective _ (label_involutive K m).injective

/-- Labels with normalized mass at most `b` on both sides. -/
def light (x : E) (m : K) (δ t b : ℝ) : Finset (Tag K) :=
  (available K x m δ).filter fun i =>
    ratio K (halfPoint x (representative K i)) t ≤ b ∧
    ratio K (halfPoint 0 (representative K i)) t ≤ b

theorem discarded_le (ht : 0 < t) (hb : 0 < b) (x : E) (m : K) (δ : ℝ) :
    ((available K x m δ \ light K x m δ t b).card : ℝ) ≤ 2 * (3:ℝ)^rank K / b := by
  let A := available K x m δ \ light K x m δ t b
  let f := fun i => ratio K (halfPoint x (representative K i)) t
  let g := fun i => ratio K (halfPoint 0 (representative K i)) t
  have fn (i) : 0 ≤ f i := zero_le_one.trans (parity K ht _).1
  have gn (i) : 0 ≤ g i := zero_le_one.trans (parity K ht _).1
  have upper (i : Tag K) (hi : i ∈ A) : b ≤ f i + g i := by
    obtain ⟨ha, hn⟩ := Finset.mem_sdiff.mp hi
    by_contra! h
    exact hn (Finset.mem_filter.mpr
      ⟨ha, (le_add_of_nonneg_right (gn i)).trans h.le,
        (le_add_of_nonneg_left (fn i)).trans h.le⟩)
  rw [le_div_iff₀ hb, ← nsmul_eq_mul, ← Finset.sum_const, two_mul]
  apply (Finset.sum_le_sum upper).trans
  rw [Finset.sum_add_distrib]
  exact add_le_add
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
      (fun i _ _ => fn i)).trans (thirds K ht x))
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
      (fun i _ _ => gn i)).trans (thirds K ht 0))

/-- The cold and hot widths need not be ordered for the counting argument. -/
theorem supply (hs : 0 < s) (ht : 0 < t) (hb : 0 < b) (x : E) (m : K) (δ : ℝ) :
    ratio K x s ≤ (light K x m δ t b).card + 2 * (3:ℝ)^rank K / b +
      (2:ℝ)^rank K * Real.exp (-Real.pi * δ / (2*s^2)) := by
  have sub : light K x m δ t b ⊆ available K x m δ := Finset.filter_subset _ _
  have eq := congrArg (Nat.cast : ℕ → ℝ) (Finset.card_sdiff_add_card_eq_card sub)
  rw [Nat.cast_add, card_available] at eq
  refine (near_bound K hs x δ).trans (add_le_add ?_ ?_)
  · linarith only [eq, discarded_le K ht hb x m δ]
  · exact mul_le_mul_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg _)) (Real.exp_pos _).le

end CVP.ParityMass.Discrete
