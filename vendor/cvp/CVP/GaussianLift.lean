module

public import CVP.LiftBounds
public import CVP.BinaryShear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Lifting a parity estimate to every power of two

One good matrix suffices simultaneously for any admissible subgroups,
including ones chosen after seeing the matrix. No new random choice is
made in the induction on the depth.
-/

@[expose] public section
noncomputable section
namespace CVP.ParityLift

open RankGap GaussianMass

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : AddSubgroup E) [DiscreteTopology L]
    {s w η : ℝ}

def density (w : ℝ) (y : E) (z : L) := weight w (y + z)

omit [FiniteDimensional ℝ E] [DiscreteTopology L] in
theorem halve (w : ℝ) (y : E) (a z : L) :
    density L w y (a + (z+z)) =
      density L (w/2) ((1/2:ℝ) • (y+a)) z := by
  unfold density weight
  simp only [AddSubgroup.coe_add]
  rw [show y+((a:E)+(z+z)) = (2:ℝ) • ((1/2:ℝ) • (y+a) + (z:E)) by module,
    norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
  congr 1
  ring

omit [FiniteDimensional ℝ E] [DiscreteTopology L] in
theorem injective : Function.Injective (twice L) := by
  intro x y eq
  apply Subtype.ext
  apply smul_right_injective E (by norm_num : (2:ℝ) ≠ 0)
  change (2:ℝ) • (x:E) = (2:ℝ) • (y:E)
  rw [two_smul, two_smul]
  exact congrArg Subtype.val eq

omit [FiniteDimensional ℝ E] [DiscreteTopology L] [InnerProductSpace ℝ E] in
theorem total_map (A : AddSubgroup L) (w : ℝ) (y : E) :
    total A (density L w y) = shifted (A.map L.subtype) w y := by
  let e := A.equivMapOfInjective L.subtype L.subtype_injective
  exact e.toEquiv.tsum_eq (fun x => weight w (y+(x:E)))

variable {K : AddSubgroup L}

/-- The base comparison for K passes to every coarser parity quotient,
because translating by an element of L preserves the denominator. -/
theorem coarse {B : AddSubgroup L} (h : K ≤ B) (hk : 0 < K.index)
    (hw : 0 < w) (hbase : ∀ y, Bounds K (density L w y) (1-η) (1+η)) (y : E) :
    Bounds B (density L w y) (1-η) (1+η) := by
  refine coarsen (f := density L w y) h hk (summable L hw y) ?_
  intro x
  have eq : (fun z => density L w y (x+z)) = density L w (y+x) := by
    funext z
    simp [density,add_assoc]
  rw [eq]
  exact hbase _

/-- The comparison for every shift at all widths starting at s lifts
with loss (1 ± η)^r. The r = 0 case has no lower width constraint. -/
theorem lift_bounds (hs : 0 < s) (hη : 0 ≤ η) (h1 : η ≤ 1)
    (hk : 0 < K.index)
    (hbase : ∀ v ≥ s, ∀ y, Bounds K (density L v y) (1-η) (1+η))
    (r : ℕ) (A : AddSubgroup L) (hA : ∀ z : L, (2^r:ℕ) • z ∈ A)
    (sub : K ≤ parity A) (width : r = 0 ∨ (2:ℝ)^(r-1)*s ≤ w) (y : E) :
    Bounds A (density L w y) ((1-η)^r) ((1+η)^r) := by
  induction r generalizing A w y with
  | zero =>
    have ht : A = ⊤ := eq_top_iff.mpr fun x _ => by simpa using hA x
    have sum : total (⊤ : AddSubgroup L) (density L w y) = ∑' x, density L w y x :=
      AddSubgroup.topEquiv.toEquiv.tsum_eq _
    simp only [ht,Bounds,sum,AddSubgroup.index_top,Nat.cast_one,pow_zero,le_refl,and_self]
  | succ r ih =>
    have hw : (2:ℝ)^r * s ≤ w := by simpa using width
    have low : s ≤ w :=
      (le_mul_of_one_le_left hs.le (one_le_pow₀ (by norm_num))).trans hw
    have hp := hs.trans_le low
    have b := coarse L sub hk hp (hbase w low) y
    rw [pow_succ,pow_succ]
    refine combine (f := density L w y) (injective L) (summable L hp y) (pow_nonneg (sub_nonneg.mpr h1) _)
      (by positivity) b ?_
    intro i
    simp_rw [halve]
    refine ih (half A) (descent A r hA) (sub.trans (parity_mono A)) ?_ _
    cases r with
    | zero => exact Or.inl rfl
    | succ j =>
      right
      rw [Nat.succ_sub_one]
      rw [pow_succ] at hw
      linarith only [hw]

open BinaryFiber BinaryShear

variable {k m : ℕ} (e : L ≃+ ((Fin k ⊕ Fin m) → ℤ))

omit [FiniteDimensional ℝ E] [DiscreteTopology L] [InnerProductSpace ℝ E] in
theorem kernel_index (M : Maps k m) : (test L e M).ker.index = 2^k := by
  rw [AddSubgroup.index_eq_card,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective
      (test L e M) (test_onto L e M)).toEquiv, Nat.card_eq_fintype_card]
  simp [Bit,ZMod.card]

theorem good_shear (hs : 0 < s) (hη : 0 ≤ η) (h1 : η ≤ 1) {M : Maps k m}
    (good : M ∉ bad L e s η)
    (r : ℕ) (A : AddSubgroup L) (hA : ∀ z : L, (2^r:ℕ) • z ∈ A)
    (sub : (test L e M).ker ≤ parity A) (width : (2:ℝ)^(r-1)*s ≤ w) (y : E) :
    (1-η)^r * shifted L w y ≤ A.index * shifted (A.map L.subtype) w y ∧
    (A.index:ℝ) * shifted (A.map L.subtype) w y ≤ (1+η)^r * shifted L w y := by
  have ik := kernel_index L e M
  have base (v) (hv : s ≤ v) (x : E) :
      Bounds (test L e M).ker (density L v x) (1-η) (1+η) := by
    have pos := shift_pos L (hs.trans_le hv) x
    have h := uniform_of_not_bad L e good hv x
    rw [← mul_div_assoc,abs_le] at h
    unfold Bounds
    rw [total_map,ik,Nat.cast_pow,Nat.cast_ofNat]
    change (1-η) * shifted L v x ≤ (2:ℝ)^k * shifted (selected L e M) v x ∧
      (2:ℝ)^k * shifted (selected L e M) v x ≤ (1+η)*shifted L v x
    exact ⟨(le_div_iff₀ pos).mp (by linarith only [h]), (div_le_iff₀ pos).mp (by linarith only [h])⟩
  have b := lift_bounds L hs hη h1 (by rw [ik]; positivity) base r A hA sub (Or.inr width) y
  rw [Bounds,total_map] at b
  exact b

end CVP.ParityLift
