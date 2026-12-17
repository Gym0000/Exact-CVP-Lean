module

public import GDD.Interface.BMPrecision
public import GDD.FiniteCode.BM.Distribution
public import GDD.FiniteCode.Precision
public import GDD.FiniteCode.NormalBits
import Mathlib.Data.Rat.Cast.Order
import Mathlib.MeasureTheory.Function.Floor

/-! # Dyadic cells of a continuous uniform draw -/

public section

namespace GDD.FiniteCode.BM

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-- The dyadic cell index of a uniform draw. Use zero off the sampling interval. -/
@[expose] noncomputable def uniformPrefix (l : ℕ) (x : ℝ) : Fin (2 ^ l) :=
  if hx : x ∈ Ico (0 : ℝ) 1 then
    ⟨⌊((2 ^ l : ℕ) : ℝ) * x⌋₊, by
      have hn : 0 < ((2 ^ l : ℕ) : ℝ) := by positivity
      exact (Nat.floor_lt (mul_nonneg hn.le hx.1)).mpr
        (by simpa using mul_lt_mul_of_pos_left hx.2 hn)⟩
  else ⟨0, by positivity⟩

theorem prefixCell_subset {l : ℕ} (k : Fin (2 ^ l)) : prefixCell k ⊆ Ico 0 1 := by
  intro x hx
  have hn : 0 < ((2 ^ l : ℕ) : ℝ) := by positivity
  have hk : (k : ℝ) + 1 ≤ ((2 ^ l : ℕ) : ℝ) := by exact_mod_cast k.isLt
  exact ⟨(by positivity : 0 ≤ (k : ℝ) / ((2 ^ l : ℕ) : ℝ)).trans hx.1,
    hx.2.trans_le ((div_le_one hn).mpr hk)⟩

theorem uniformPrefix_eq {l : ℕ} {k : Fin (2 ^ l)} {x : ℝ} (hx : x ∈ Ico 0 1) :
    uniformPrefix l x = k ↔ x ∈ prefixCell k := by
  have hn : 0 < ((2 ^ l : ℕ) : ℝ) := by positivity
  rw [uniformPrefix, dite_eq_left hx, Fin.ext_iff]
  change ⌊((2 ^ l : ℕ) : ℝ) * x⌋₊ = k.val ↔ _
  rw [Nat.floor_eq_iff (mul_nonneg hn.le hx.1), prefixCell,
    mem_Ico, div_le_iff₀ hn, lt_div_iff₀ hn, mul_comm x]

theorem mem_uniformPrefix_cell {x : ℝ} {l : ℕ} (hx : x ∈ Ico 0 1) :
    x ∈ prefixCell (uniformPrefix l x) := (uniformPrefix_eq hx).mp rfl

@[fun_prop] theorem measurable_uniformPrefix (l : ℕ) : Measurable (uniformPrefix l) := by
  apply measurable_to_countable'
  intro k
  have hcell : MeasurableSet (prefixCell k) := measurableSet_Ico
  have heq : uniformPrefix l ⁻¹' {k} = prefixCell k ∪
      ((Ico (0 : ℝ) 1)ᶜ ∩ {x | (⟨0, by positivity⟩ : Fin (2 ^ l)) = k}) := by
    ext x
    by_cases hx : x ∈ Ico 0 1
    · simp [hx, uniformPrefix_eq hx]
    · have hc : x ∉ prefixCell k := fun h ↦ hx (prefixCell_subset k h)
      simp [uniformPrefix, hx, hc]
  rw [heq]
  exact hcell.union (measurableSet_Ico.compl.inter (MeasurableSet.const _))

/-- The `l`-bit prefix is exactly uniform among the `2^l` labels. -/
theorem uniformPrefix_uniform (l : ℕ) :
    MeasurePreserving (uniformPrefix l) unitUniform (uniformOn univ) := by
  refine ⟨measurable_uniformPrefix l, Measure.ext_of_singleton fun k ↦ ?_⟩
  rw [Measure.map_apply (measurable_uniformPrefix l) (measurableSet_singleton k), unitUniform,
    Measure.restrict_apply (measurable_uniformPrefix _ (measurableSet_singleton _)),
    uniformOn_univ, Measure.count_singleton, Fintype.card_fin]
  have hs : (uniformPrefix l ⁻¹' {k}) ∩ Ioo (0 : ℝ) 1 = prefixCell k \ {0} := by
    ext x
    constructor
    · rintro ⟨hx, h⟩
      exact ⟨(uniformPrefix_eq (Ioo_subset_Ico_self h)).1 hx, by simpa using h.1.ne'⟩
    · rintro ⟨hx, h₀⟩
      have h := prefixCell_subset k hx
      exact ⟨(uniformPrefix_eq h).2 hx, lt_of_le_of_ne h.1 (by simpa using Ne.symm h₀), h.2⟩
  have hn : 0 < ((2 ^ l : ℕ) : ℝ) := by positivity
  rw [hs, measure_sdiff_null (measure_singleton 0), prefixCell, Real.volume_Ico, ← sub_div,
    add_sub_cancel_left, ENNReal.ofReal_div_of_pos hn, ENNReal.ofReal_one]
  norm_cast

/-- The independent uniform prefix pair for one Box–Muller call. -/
@[expose] noncomputable def pairPrefix (l : ℕ) (w : ℝ × ℝ) : PrefixPair l :=
  (uniformPrefix l w.1, uniformPrefix l w.2)

theorem pairPrefix_uniform (l : ℕ) :
    MeasurePreserving (pairPrefix l) (unitUniform.prod unitUniform)
      ((uniformOn univ).prod (uniformOn univ)) :=
  (uniformPrefix_uniform l).prod (uniformPrefix_uniform l)

/-- The exact rational midpoint of the dyadic cell. -/
@[expose] def cellMidpoint {l : ℕ} (k : Fin (2 ^ l)) : ℚ :=
  ((k.val : ℚ) + 1 / 2) / (2 : ℚ) ^ l

theorem cast_cellMidpoint {l : ℕ} (k : Fin (2 ^ l)) :
    (cellMidpoint k : ℝ) = ((k : ℝ) + 1 / 2) / ((2 ^ l : ℕ) : ℝ) := by
  simp [cellMidpoint]

theorem cellMidpoint_mem {l : ℕ} (k : Fin (2 ^ l)) : (cellMidpoint k : ℝ) ∈ prefixCell k := by
  rw [prefixCell, cast_cellMidpoint]
  have hn : 0 < ((2 ^ l : ℕ) : ℝ) := by positivity
  exact ⟨div_le_div_of_nonneg_right (by linarith) hn.le,
    div_lt_div_of_pos_right (by linarith) hn⟩

theorem abs_sub_cellMidpoint_le {l : ℕ} {k : Fin (2 ^ l)} {x : ℝ} (hx : x ∈ prefixCell k) :
    |x - (cellMidpoint k : ℝ)| ≤ dyadicStep l / 2 := by
  have hone : (1 : ℝ) / ((2 ^ l : ℕ) : ℝ) = dyadicStep l := by simp [dyadicStep, one_div]
  have hhalf : (1 / 2 : ℝ) / ((2 ^ l : ℕ) : ℝ) = dyadicStep l / 2 := by rw [← hone]; ring
  rw [prefixCell, mem_Ico, add_div, hone] at hx
  rw [cast_cellMidpoint, add_div, hhalf, abs_le]
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem prefixCell_subset_guard {l : ℕ} {ρ : ℝ} {k : Fin (2 ^ l)} (hk : prefixAccepted ρ k) :
    prefixCell k ⊆ Icc ρ (1 - ρ) :=
  fun _ hx ↦ ⟨hk.1.trans hx.1, hx.2.le.trans hk.2⟩

/-- A cell containing a draw in `[2ρ, 1-2ρ]` passes the closed radial cell guard. -/
theorem uniformPrefix_accepted_of_interior {l : ℕ} {ρ x : ℝ} (hρ : 0 < ρ)
    (hwidth : dyadicStep l ≤ ρ) (hx : x ∈ Icc (2 * ρ) (1 - 2 * ρ)) :
    prefixAccepted ρ (uniformPrefix l x) := by
  have hx' : x ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hc := mem_uniformPrefix_cell (l := l) hx'
  have hone : (1 : ℝ) / ((2 ^ l : ℕ) : ℝ) = dyadicStep l := by simp [dyadicStep, one_div]
  rw [prefixCell, mem_Ico, add_div, hone] at hc
  unfold prefixAccepted
  rw [add_div, hone]
  exact ⟨by linarith [hx.1, hc.2], by linarith [hx.2, hc.1]⟩

/-- Exact integer comparisons for the closed radial cell guard with `ρ = 2⁻ᴸ`. -/
@[expose] def radialCellAccepted {l : ℕ} (L : ℕ) (k : Fin (2 ^ l)) : Prop :=
  2 ^ l ≤ k.val * 2 ^ L ∧ (k.val + 1) * 2 ^ L + 2 ^ l ≤ 2 ^ l * 2 ^ L

instance {l : ℕ} (L : ℕ) (k : Fin (2 ^ l)) : Decidable (radialCellAccepted L k) := by
  unfold radialCellAccepted
  infer_instance

theorem radialCellAccepted_iff {l : ℕ} (L : ℕ) (k : Fin (2 ^ l)) :
    radialCellAccepted L k ↔ prefixAccepted (dyadicStep L) k := by
  let A : ℝ := ((2 ^ l : ℕ) : ℝ)
  let R : ℝ := ((2 ^ L : ℕ) : ℝ)
  have hA : 0 < A := by dsimp [A]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hstep : dyadicStep L = 1 / R := by simp [dyadicStep, R, one_div]
  have hcast : radialCellAccepted L k ↔
      A ≤ (k : ℝ) * R ∧ ((k : ℝ) + 1) * R + A ≤ A * R := by
    unfold radialCellAccepted A R
    exact_mod_cast Iff.rfl
  rw [hcast, prefixAccepted, hstep]
  change _ ↔ 1 / R ≤ (k : ℝ) / A ∧ ((k : ℝ) + 1) / A ≤ 1 - 1 / R
  have h₁ : 1 / R ≤ (k : ℝ) / A ↔ A ≤ (k : ℝ) * R := by
    rw [le_div_iff₀ hA, div_mul_eq_mul_div, one_mul, div_le_iff₀ hR]
  have h₂ : ((k : ℝ) + 1) / A ≤ 1 - 1 / R ↔ ((k : ℝ) + 1) * R + A ≤ A * R := by
    rw [div_le_iff₀ hA, sub_mul, one_mul, le_sub_iff_add_le]
    have he : ((k : ℝ) + 1 + 1 / R * A) * R = ((k : ℝ) + 1) * R + A := by
      rw [add_mul, mul_right_comm (1 / R) A R, div_mul_cancel₀ _ hR.ne', one_mul]
    rw [← he]
    exact ⟨fun h ↦ mul_le_mul_of_nonneg_right h hR.le, fun h ↦ le_of_mul_le_mul_right h hR⟩
  rw [h₁, h₂]

/-- The excluded ends of the radial uniform interval cost at most `4ρ`. -/
theorem unitUniform_loss_le {ρ : ℝ} (hρ : 0 < ρ) (hρ₄ : 4 * ρ ≤ 1) :
    unitUniform.real (Icc (2 * ρ) (1 - 2 * ρ))ᶜ ≤ 4 * ρ := by
  have hsub : Icc (2 * ρ) (1 - 2 * ρ) ⊆ Ioo (0 : ℝ) 1 := by
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have huniv : unitUniform.real univ = 1 := by simp [measureReal_def]
  rw [measureReal_compl measurableSet_Icc, huniv, measureReal_def, unitUniform,
    Measure.restrict_apply measurableSet_Icc, inter_eq_left.mpr hsub, Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith)]
  linarith

end GDD.FiniteCode.BM
