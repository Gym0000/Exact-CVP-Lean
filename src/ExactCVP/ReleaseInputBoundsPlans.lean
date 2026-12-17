import ExactCVP.ReleaseInputBoundsTargets

/-!
# Data supplied to the recursive table builder

All windows of the deterministic projection plan are bounded before any
child table is sampled. The matrix and target in a frame are the actual
projected suffix in the original ambient space.
-/

namespace CVPRelease.InputBounds

open Spec (Basis)
open Spine (Fits Frame)
open CVP.Parameters (ell Schedule)
open RationalChart (projectOff)
open ActualTags (queries tolerance)

variable {m n k L : ℕ} {A B : Basis m n} {t y : Fin m → ℚ}
  {s : CVPBase.LLLState m n} {q : ℚ}

theorem Target.image (h : Target A t L) (hk : k ≤ n) :
    ProjectionBits.Bounds (W L) (Projector.image A k) (projectOff A k t) :=
  h.projection.suffix hk

theorem ell_bound (hn : n ≤ L) : ell n ≤ base L := by
  apply Nat.clog_le_of_le_pow
  exact (show 2*n ≤ base L by unfold base; omega).trans Nat.lt_two_pow_self.le

theorem growth_bound (hn : n ≤ L) : Spine.growth n ≤ 32 * base L ^ 4 := by
  have he := ell_bound hn
  have he4 := Nat.pow_le_pow_left he 4
  have hb := le_power L (d := 4) (by decide)
  have h1 := one_le_power L 4
  rw [Spine.growth_eq]
  omega

theorem windows_bound (hn : n ≤ L) :
    142 * base L ^ 9 + (n + 1) * Spine.growth n ≤ W L := by
  have hb := le_base L
  have hh : (n + 1) * Spine.growth n ≤ 32 * base L ^ 9 := by
    calc
      _ ≤ base L * (32 * base L ^ 4) := Nat.mul_le_mul (by omega) (growth_bound hn)
      _ = 32 * base L ^ 5 := by ring
      _ ≤ _ := Nat.mul_le_mul_left 32 (base_pow L (by decide))
  exact (show 142 * base L ^ 9 + (n + 1) * Spine.growth n ≤ 174 * base L ^ 9 by omega).trans
    (power_le_W L (by decide) (by decide))

/-- The zero sentinel is included at rank zero. -/
theorem index_le (xs : Fin k → ℚ) (v : ℚ) (n : ℕ) :
    (Next.step xs v n).index ≤ Pick.count n := by
  change Pick.search (Pick.gap xs v n) (Pick.count n) ≤ Pick.count n
  rcases Nat.eq_zero_or_pos (Pick.count n) with e | hp
  · rw [e]
    exact le_rfl
  · exact (Pick.search_spec _ hp).2.1

/-- A frame uses the actual step on the indicated matrix image. The three
windows cover every candidate, including the computed minimizer. -/
structure FrameBounds (A : Basis m n) (t : Fin m → ℚ) (L : ℕ) (f : Frame n) : Prop where
  context : Spine.Context (Projector.squares A) n f
  result : f.result = Projector.step (Projector.image A f.start) f.variance n
  index : f.result.index ≤ Pick.count n
  projection : ProjectionBits.Bounds (W L) (Projector.image A f.start) (projectOff A f.start t)
  data : ∀ j, Fits (W L) (f.data (Projector.squares A) j)
  variance : Fits (W L) f.variance
  next : ∀ z, f.result.variance = some z → 0 < z ∧ Fits (W L) z
  windows : ∀ i ≤ Pick.count n, Fits (W L) (Pick.qSq f.variance n i) ∧
    Fits (W L) (Pick.rSq f.variance n i) ∧ Fits (W L) (Pick.wSq f.variance n i)

/-- The trace has an actual terminal cut, even on a failed greedy path.
There is no condition on the mass ratio at this scale. -/
structure PlanBounds (A : Basis m n) (t : Fin m → ℚ) (q : ℚ) (L : ℕ) : Prop where
  trace : Spine.Trace (Projector.squares A) n (Spine.plan (Projector.squares A) q n)
  length : (Spine.plan (Projector.squares A) q n).length ≤ W L
  count : Pick.count n ≤ W L
  frames : ∀ f ∈ Spine.plan (Projector.squares A) q n, FrameBounds A t L f

theorem Input.plan (h : Input B t L) (st : StateBounds B s L k)
    (hy : Target s.basis y L) (hq : Scale s.basis q L) : PlanBounds s.basis y q L := by
  have pos (j) := (Projector.squares_pos s.basis st.stage.represents.independent j).le
  have tr := Spine.plan_trace (le_refl n) pos hq.positive
  have gs (j) : Fits (142 * base L ^ 9) (Projector.squares s.basis j) :=
    (st.stage.gs j).2.mono ((Nat.pow_le_pow_left h.scale 6).trans
      ((base_pow L (by decide : 6 ≤ 9)).trans (Nat.le_mul_of_pos_left _ (by decide))))
  have win := windows_bound h.cols
  have var : 142 * base L ^ 9 + n * Spine.growth n ≤ W L :=
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ n)) _).trans win
  have cnt : Pick.count n ≤ W L := by
    rw [Pick.count_eq]
    exact (Nat.pow_le_pow_left (ell_bound h.cols) 3).trans (pow_le_W L (by decide))
  have len : n + 1 ≤ base L := by have := h.cols; have := le_base L; omega
  refine ⟨tr, (Spine.length_plan ..).2.trans (len.trans (base_le_W L)), cnt, ?_⟩
  intro f hf
  have ctx := tr.context f hf
  obtain ⟨data, variance, next, windows⟩ :=
    Spine.plan_bits (le_refl n) pos hq.positive gs hq.small f hf
  refine ⟨ctx, ?_, ?_, hy.image ctx.bounded,
    fun j => (data j).mono (power_le_W L (by decide) (by decide)), variance.mono var,
    fun z hz => ⟨(ctx.next pos hz).1, (next z hz).mono var⟩, ?_⟩
  · rw [Projector.step_image]
    exact ctx.computed
  · rw [ctx.computed]
    exact index_le ..
  · intro i hi
    obtain ⟨a, b, c⟩ := windows i hi
    exact ⟨a.mono win, b.mono win, c.mono win⟩

/-- Numerical preconditions for a list call, including its actual margin.
Only the variance needs to be strictly positive. -/
structure TableInput (A : Basis m n) (t : Fin m → ℚ) (q margin : ℚ) (L : ℕ) : Prop where
  independent : LinearIndependent ℚ A.col
  basis : ∀ i j, Fits (W L) (A i j)
  target : Target A t L
  scale : Scale A q L
  marginNonneg : 0 ≤ margin
  marginFits : Fits (W L) margin
  plan : PlanBounds A t q L

/-- The direct call uses zero. A warm pair uses the first scale for its
tolerance and the second for the variance of each shifted target. -/
structure Tables (A : Basis m n) (t : Fin m → ℚ) (L : ℕ) : Prop where
  direct : ∀ q ∈ GridSolve.widths A, TableInput A t q RationalChart.Exact.zero L
  warm : ∀ (c : Schedule) (w : Fin n → Bool), ∀ u ∈ GridSolve.widths A,
    ∀ v ∈ GridSolve.widths A,
      TableInput A (queries A t w).1 v (tolerance c n u) L ∧
      TableInput A (queries A t w).2 v (tolerance c n u) L

theorem Input.tables (h : Input B t L) (st : StateBounds B s L k)
    (grid : GridBounds s.basis L) (targets : Targets s.basis t L) : Tables s.basis t L := by
  have make {z : Fin m → ℚ} {a b : ℚ} (hz : Target s.basis z L) (ha : a ∈ GridSolve.widths s.basis)
      (hb : 0 ≤ b ∧ Fits (W L) b) : TableInput s.basis z a b L :=
    ⟨st.stage.represents.independent, st.basis, hz, grid.scale a ha, hb.1, hb.2,
      h.plan st hz (grid.scale a ha)⟩
  constructor
  · intro a ha
    have hz : Fits 1 RationalChart.Exact.zero := by unfold Fits; decide
    exact make targets.direct ha ⟨le_rfl, hz.mono ((base_pos L).trans_le (base_le_W L))⟩
  · intro c w a ha b hb
    have margin := (grid.scale a ha).tolerance c
    exact ⟨make (targets.warm w).1 hb margin, make (targets.warm w).2 hb margin⟩

#print axioms Target.image
#print axioms ell_bound
#print axioms growth_bound
#print axioms windows_bound
#print axioms index_le
#print axioms Input.plan
#print axioms Input.tables

end CVPRelease.InputBounds
