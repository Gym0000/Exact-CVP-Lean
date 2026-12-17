import ExactCVP.ReleaseTotalWidthPaths

/-!
# Bounds for the support of the actual recursive constructor

All conclusions are for the unconditioned support. In particular, the
empty atom of a nonterminal build has the same tape guarantees.
-/

namespace CVPRelease.TotalWidth

open CVP.IntegerAveraging RecPlan
open RecursiveWidth (Path PathBounds TableBounds bitCount forestBits forestBits_mono
  build_support_iff path_of_support increment width polynomial width_le_polynomial
  inputWidth inputWidth_le_iff)

variable {p m n W b f : ℕ} {c : CVP.Parameters.Schedule}
    {A : Spec.Basis p m} {t : Fin p → ℚ} {v : ℚ}
    {ys : List (Vec (m-(Projector.step A v n).cut.val))}

/-- Arbitrary fuel, measured at the dimension after the first cut. -/
theorem grow_bounds (ok : Regime.Valid c n) (hm : m ≤ n)
    (hA : LinearIndependent ℚ A.col) (hv : 0 < v)
    (ha : ∀ i j, Spine.Fits W (A i j)) (ht : ∀ i, Spine.Fits W (t i))
    (hV : Spine.Fits W v) (hys : ys ∈ (grow fair n b f A t v).support) :
    TableBounds n b ((m-(Projector.step A v n).cut.val) * increment p n W) ys := by
  obtain ⟨_, path⟩ := path_of_support hys
  exact (all_paths ok hm hA hv ha ht hV path).rank

/-- Public fuel with the sharper post-cut dimension retained. -/
theorem build_rank_bounds (ok : Regime.Valid c n) (hm : m ≤ n)
    (hA : LinearIndependent ℚ A.col) (hv : 0 < v)
    (ha : ∀ i j, Spine.Fits W (A i j)) (ht : ∀ i, Spine.Fits W (t i))
    (hV : Spine.Fits W v) (hys : ys ∈ (build fair n b A t v).support) :
    TableBounds n b ((m-(Projector.step A v n).cut.val) * increment p n W) ys :=
  grow_bounds ok hm hA hv ha ht hV (f := m+1) hys

/-- A common width for all confidence levels and all table outcomes. -/
theorem build_bounds (ok : Regime.Valid c n) (hm : m ≤ n)
    (hA : LinearIndependent ℚ A.col) (hv : 0 < v)
    (ha : ∀ i j, Spine.Fits W (A i j)) (ht : ∀ i, Spine.Fits W (t i))
    (hV : Spine.Fits W v) (hys : ys ∈ (build fair n b A t v).support) :
    TableBounds n b (width p n W) ys :=
  (build_rank_bounds ok hm hA hv ha ht hV hys).mono
    (Nat.mul_le_mul_right _ ((Nat.sub_le ..).trans hm))

theorem build_width (ok : Regime.Valid c n) (hm : m ≤ n)
    (hA : LinearIndependent ℚ A.col) (hv : 0 < v)
    (ha : ∀ i j, Spine.Fits W (A i j)) (ht : ∀ i, Spine.Fits W (t i))
    (hV : Spine.Fits W v) (hys : ys ∈ (build fair n b A t v).support) :
    ∀ y ∈ ys, ∀ j, (y j).natAbs.size ≤ width p n W :=
  fun y hy => ((build_bounds ok hm hA hv ha ht hV hys).fits y hy).size

theorem build_polynomial (ok : Regime.Valid c n) (hm : m ≤ n)
    (hA : LinearIndependent ℚ A.col) (hv : 0 < v)
    (ha : ∀ i j, Spine.Fits W (A i j)) (ht : ∀ i, Spine.Fits W (t i))
    (hV : Spine.Fits W v) (hys : ys ∈ (build fair n b A t v).support) :
    ∀ y ∈ ys, ∀ j, (y j).natAbs < 2 ^ polynomial p n W :=
  ((build_bounds ok hm hA hv ha ht hV hys).mono (width_le_polynomial ..)).fits

/-- Direct specialization to the executable input width. -/
theorem from_input (ok : Regime.Valid c n) (hm : m ≤ n)
    (hA : LinearIndependent ℚ A.col) (hv : 0 < v)
    (hys : ys ∈ (build fair n b A t v).support) :
    TableBounds n b (width p n (inputWidth A t v)) ys := by
  obtain ⟨ha, ht, hV⟩ := (inputWidth_le_iff (A := A) (t := t) (v := v)).mp le_rfl
  exact build_bounds ok hm hA hv ha ht hV hys

/-- Support gives existence. The universal clause covers every producing
path, even when many tape strings lead to the same table. -/
theorem build_tapes (ok : Regime.Valid c n) (hm : m ≤ n)
    (hA : LinearIndependent ℚ A.col) (hv : 0 < v)
    (ha : ∀ i j, Spine.Fits W (A i j)) (ht : ∀ i, Spine.Fits W (t i))
    (hV : Spine.Fits W v) (hys : ys ∈ (build fair n b A t v).support) :
    (∃ ts, Path n b (m+1) A t v ys ts) ∧
      ∀ ts, Path n b (m+1) A t v ys ts →
        PathBounds p n W b ys ts ∧ bitCount ts ≤ 2 * forestBits p n W b n := by
  refine ⟨build_support_iff.mp hys, fun ts path => ?_⟩
  have h := all_paths ok hm hA hv ha ht hV path
  exact ⟨h, h.total.trans (Nat.mul_le_mul_left _ (forestBits_mono ((Nat.sub_le ..).trans hm)))⟩

end CVPRelease.TotalWidth
