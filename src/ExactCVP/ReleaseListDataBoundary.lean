import ExactCVP.ReleaseListDataEmpty

/-! # Address independence, coincident scales and rejected occurrences -/

namespace CVPRelease.ListData

open CVP.Parameters (Schedule cold hot labels table)
open Spec (Basis Coeff)
open RootReturn (Data)
open TrialTable (coldPairs hotPairs)
open ForestInput (prefixOf count)
open RecPlan (fair)
open FinishRate (rowWidth)
open SpineBudget (coefficients)

variable {m n L : ℕ} {c : Schedule} {D : Data m n} {B : Basis m n}
    {t : Fin m → ℚ} {us raw : List (Coeff n)} {v : Grid.Width}

/-- Relocating just the four addresses leaves all conclusions valid.
These are arithmetic facts and do not require disjoint memory regions. -/
theorem Bounds.addresses (h : Bounds c D L) (fields matrix target moves : ℕ) :
    Bounds c { D with fields, matrix, target, moves } L := by
  cases h
  constructor <;> assumption

/-- The main guard separates the two depths. Even the smaller depth
covers the scheduled reduction, and the other part of the split is live. -/
theorem Bounds.dimensions (h : Bounds c D L) :
    0 < m ∧ 4 ≤ n ∧ n ≤ m ∧ cold c n < hot c n ∧
    8 * (CVP.Parameters.maxDepth n + 1) ≤ D.d ∧
    0 < n - 15*D.d ∧ 15*D.d + (n - 15*D.d) = n := by
  have valid := Regime.runs_iff.mp h.main
  have low := valid.reduction
  have dim := h.dimension
  have high := h.cut.2.1
  have rank := valid.rank
  have sep : cold c n < hot c n := by
    unfold cold labels at low ⊢
    omega
  have depth : cold c n ≤ D.d := by
    rcases h.widths with ⟨d, _⟩ | ⟨d, _⟩ <;> omega
  exact ⟨by omega, rank, dim, sep, low.trans depth, by omega, h.original.split⟩

/-- A positive denominator belongs to the original margin even when the
numerator vanishes. On the main schedule only the direct branch has zero
margin, regardless of which tag or which scale was selected. -/
theorem Bounds.margin_zero_iff (h : Bounds c D L) :
    (D.b : ℚ) / D.q = 0 ↔ D.d = cold c n := by
  rcases h.widths with ⟨d, _, _, b, _⟩ | ⟨d, _, _, u, hu, b, _⟩
  · simp [d, b]
  · have sep := h.dimensions.2.2.2.1
    have low := (Regime.runs_iff.mp h.main).reduction
    have pl : 0 < labels c n := by have := (GridArgs.nested c n).1; omega
    have pu : 0 < u.1 := (InputBounds.square_positive (A := D.A) (List.mem_filter.mp hu).1).1
    have pb : 0 < D.b := b.symm ▸ Int.natCast_pos.mpr (Nat.mul_pos pl pu)
    have r : 0 < (D.b : ℚ) / D.q := div_pos (by exact_mod_cast pb) (by exact_mod_cast h.qPos)
    exact iff_of_false r.ne' (by omega)

namespace Boundary

/-- Every retained hot pair is also cold. Use the identical pair for
all three descriptors, allow all four addresses to coincide, and use
an arbitrary tag on the two sides. -/
theorem coincident (f : Family c B t us L) (hv : v ∈ hotPairs B c) (w : Fin n → Bool) :
    let direct : Data m n := ⟨B, t, prefixOf B (cold c n) 4 us, 0, 0, 0, 0,
      cold c n, n - labels c n, v.1, v.2, 0, 1⟩
    let shifted := fun y : Fin m → ℚ =>
      (⟨B, y, us, 0, 0, 0, 0, hot c n, table n, v.1, v.2,
        (labels c n * v.1 : ℕ), v.2⟩ : Data m n)
    Bounds c direct L ∧ Bounds c (shifted (ActualTags.queries B t w).1) L ∧
      Bounds c (shifted (ActualTags.queries B t w).2) L := by
  intro direct shifted
  have lower := (GridArgs.nested c n).1.trans (GridArgs.nested c n).2.1
  have first : v ∈ coldPairs B c := by
    obtain ⟨mem, ok⟩ := List.mem_filter.mp hv
    exact List.mem_filter.mpr ⟨mem, GridFilter.keep_iff.mpr
      ((Nat.mul_le_mul_left 16 lower).trans (GridFilter.keep_iff.mp ok))⟩
  exact ⟨f.direct first rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    f.hot first hv w rfl (.inl rfl) rfl rfl rfl rfl rfl rfl rfl,
    f.hot first hv w rfl (.inr rfl) rfl rfl rfl rfl rfl rfl rfl⟩

/-- A numerical check on the conversion alone. The common factors in
36/100 and 6/6 disappear from the values but remain in the descriptor. -/
theorem unreduced (D : Data m n) :
    let E := { D with x := 36, y := 100, b := 6, q := 6 }
    ListSpine.variance E = 9/25 ∧ (E.b : ℚ) / E.q = 1 ∧
    (E.x, E.y) ≠ (9, 25) ∧ E.x.size = 6 ∧ E.y.size = 7 ∧
    E.b.natAbs.size = 3 ∧ E.q.natAbs.size = 3 ∧
    GeneralForest.run fair E.d E.A E.t ((E.x : ℚ) / E.y) E.a (count n 4) 6 =
      ForestInput.raw E.A E.t (9/25) fair E.d E.a 4 := by
  intro E
  have r : (E.x : ℚ) / E.y = 9/25 := by
    change ((36 : ℕ) : ℚ) / ((100 : ℕ) : ℚ) = _
    norm_num
  have δ : (E.b : ℚ) / E.q = 1 := by
    change ((6 : ℤ) : ℚ) / ((6 : ℤ) : ℚ) = 1
    norm_num
  have words : ((36, 100) : ℕ × ℕ) ≠ (9, 25) ∧ (36 : ℕ).size = 6 ∧ (100 : ℕ).size = 7 ∧
      (6 : ℤ).natAbs.size = 3 := by decide
  obtain ⟨ne, sx, sy, sb⟩ := words
  exact ⟨(variance_eq E).trans r, δ, ne, sx, sy, sb, sb, by rw [r]; rfl⟩

/-- Apply the bounds before testing the list against its actual cutoff.
At equality the entire trimmed list returns. On overflow it disappears,
but the same signed bounds still hold at every raw index. -/
theorem cutoff (h : Bounds c D L)
    (mem : raw ∈ (GeneralForest.run fair D.d D.A D.t ((D.x : ℚ) / D.y) D.a
      (count n 4) 6).support) :
    let fuel := CleanList.cap D.A D.d ((D.x : ℚ) / D.y)
    let ys := CVP.NearTable.output D.A D.t D.us raw fuel ((D.b : ℚ) / D.q)
    (ys.length = Lists.budget D.a D.d → D.out raw = ys) ∧
    (Lists.budget D.a D.d < ys.length → D.out raw = []) ∧
    raw.length ≤ count n 4 * Front.cap D.a D.d (Regime.pad n) ∧
    (∀ i : Fin raw.length, ∀ j, (raw.get i j).natAbs.size ≤ coefficients n L) ∧
    rowWidth (raw.filter fun z => (CleanList.correct D.A D.t D.us fuel z).1.isNone) ≤
      coefficients n L := by
  intro fuel ys
  have result : D.out raw = Lists.checked D.a D.d ys := by
    unfold ys fuel
    rw [CleanList.cap_eq]
    rfl
  have all := raw_signed h.original mem
  refine ⟨fun eq => ?_, fun excess => ?_, (h.raw raw mem).1,
    fun i => all _ (List.get_mem raw i), FinishRate.rowWidth_le.mpr ?_⟩
  · rw [result, Lists.checked, ite_eq_left eq.le]
  · rw [result, Lists.checked, ite_eq_right excess.not_ge]
  · exact fun z hz => all z (List.mem_filter.mp hz).1

end Boundary

#print axioms Bounds.addresses
#print axioms Bounds.dimensions
#print axioms Bounds.margin_zero_iff
#print axioms Boundary.coincident
#print axioms Boundary.unreduced
#print axioms Boundary.cutoff

end CVPRelease.ListData
