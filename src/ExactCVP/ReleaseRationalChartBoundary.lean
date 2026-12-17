import ExactCVP.ReleaseRationalChartLeaf

/-!
# Boundary cases and kernel-checked examples

The identities for endpoint cuts are uniform in the ambient dimension.
The concrete examples inspect reduced rationals directly, including a
nontrivial circular shear and a nonsquare input scale.
-/

namespace CVPRelease.RationalChart

open CVP.BinaryFiber CVP.FlagBasis CVPBase

variable {m n d : ℕ} (C : Matrix (Fin m) (Fin n) ℚ)

/-- At cut zero the full displacement is visible to the suffix. -/
theorem projectOff_zero (x : Fin m → ℚ) : projectOff C 0 x = x := by
  apply euclideanEmbedding_injective
  rw [embed_projectOff]
  simp [flag, Submodule.starProjection_top]

theorem projectOn_zero (x : Fin m → ℚ) : projectOn C 0 x = 0 := by
  funext r
  simp only [projectOn, Exact.sub_eq, projectOff_zero, sub_self, Pi.zero_apply]

/-- The empty prefix consumes no bits and always returns its unique state. -/
theorem reader_empty (Q : ℚ) (target u : Fin m → ℚ) (precision : ℕ) :
    Reverse.tapeBits 0 (widthBits C (Nat.zero_le n) Q) precision = 0 ∧
    (∀ x, reader C (Nat.zero_le n) Q target u precision x = fun _ => 0) ∧
    (Draw.uniform _).map (reader C (Nat.zero_le n) Q target u precision) =
      PMF.pure (fun _ => 0) :=
  Reverse.empty _ _ (widthSq C (Nat.zero_le n) Q) (center C (Nat.zero_le n) target u)

/-- At a full cut the representative vanishes even in a larger row space. -/
theorem suffixLift_full (y : Fin (n-n) → ℤ) : suffixLift C n y = 0 := by
  have hy : y = 0 := by
    funext i
    exact False.elim (Nat.not_lt_zero i.val (by simpa only [Nat.sub_self] using i.isLt))
  change Exact.point C (ChartBasis.concat n (0 : Fin n → ℤ) y) = 0
  rw [hy, ChartBasis.concat_zero_zero, Exact.point_eq]
  simp only [Pi.zero_apply, Int.cast_zero]
  exact Matrix.mulVec_zero C

/-- No positivity assertion at a dependent column. Both divisions are total. -/
theorem dependent_column (hd : d ≤ n) (i : Fin d) (h : rationalGS C (i.castLE hd) = 0)
    (Q : ℚ) (target u : Fin m → ℚ) (z : Fin d → ℤ) :
    center C hd target u i z = 0 ∧ widthSq C hd Q i = 0 := by
  simp [center_eq, widthSq_eq, gsLengthSq, h]

section Examples

-- Columns (1,1,0,0), (1,0,1,0), (2,0,-1,0). The last row of every point is zero.
private def exampleMatrix : Matrix (Fin 4) (Fin 3) ℚ :=
  fun r j => Exact.integer (match r.val, j.val with
    | 0, 2 => 2
    | 0, _ => 1
    | 1, 0 => 1
    | 2, 1 => 1
    | 2, 2 => -1
    | _, _ => 0)

private def exampleTarget (r : Fin 4) : ℚ :=
  Exact.integer (match r.val with | 1 => -1 | 3 => 7 | _ => 1)

private def exampleSuffix (_ : Fin (3-2)) : ℤ := -2

private def exampleState (j : Fin 2) : ℤ := if j.val = 0 then 99 else -3

/-- The large current coordinate is ignored. The negative later draw contributes
to the first center. The second GS direction has squared length 3/2. -/
theorem rectangular_parameters :
    let h : 2 ≤ 3 := by decide
    let c := center exampleMatrix h exampleTarget (suffixLift exampleMatrix 2 exampleSuffix)
    c 0 exampleState = ⟨7, 2, by decide, by decide⟩ ∧
    c 1 exampleState = ⟨4, 3, by decide, by decide⟩ ∧
    widthSq exampleMatrix h 5 0 = ⟨5, 2, by decide, by decide⟩ ∧
    widthSq exampleMatrix h 5 1 = ⟨10, 3, by decide, by decide⟩ := by
  decide

/-- A target component perpendicular to every column survives in the suffix only. -/
theorem rectangular_shifts :
    let v := suffixShift exampleMatrix 2 exampleTarget exampleSuffix
    let w := prefixShift exampleMatrix 2 exampleTarget exampleSuffix
    v 0 = ⟨-7, 3, by decide, by decide⟩ ∧ w 0 = ⟨-8, 3, by decide, by decide⟩ ∧
    v 3 = -7 ∧ w 3 = 0 := by
  decide

/-- The first comparison passes at equality. A later failure ends the scan. -/
theorem width_boundary :
    (wideCut exampleMatrix 511 4).val = 0 ∧
    (wideCut exampleMatrix 512 4).val = 2 ∧
    (wideCut exampleMatrix 768 4).val = 3 := by
  decide

private def repeated : Matrix (Fin 2) (Fin 3) ℚ :=
  fun i j => if (if j.val < 2 then 0 else 1) = i.val then Exact.integer 1 else Exact.zero

/-- A repeated column does not suppress a later independent direction. -/
theorem repeated_column :
    Exact.lengthSq repeated 0 = 1 ∧ Exact.lengthSq repeated 1 = 0 ∧
    Exact.lengthSq repeated 2 = 1 ∧ widthSq repeated (le_refl 3) 5 1 = 0 := by
  decide

private def unitInput : Matrix (Fin 16) (Fin (15*1+1)) ℚ :=
  fun i j => if i.val = j.val then Exact.integer 1 else Exact.zero

private def onesKey : Maps (15*1) 1 := fun _ _ => (⟨1, Nat.lt_succ_self 1⟩ : Fin 2)

/-- A nonempty binary lift at level one. The first column doubles, and the
zero-prefix representative has first coordinate -3 from the suffix. -/
theorem shear_boundary :
    levelLift unitInput onesKey 1 15 (fun _ => -3) 0 = -3 ∧
    levelMatrix unitInput onesKey 1 0 0 = 2 ∧
    levelMatrix unitInput onesKey 1 14 14 = 1 ∧
    levelMatrix unitInput onesKey 1 0 15 = 1 := by
  decide

theorem shear_width_boundary :
    levelWidthSq unitInput onesKey 1 (by decide : 15 ≤ 15*1+1) 5 0 =
      ⟨5, 4, by decide, by decide⟩ := by
  decide +kernel

theorem shear_center_boundary :
    levelCenter unitInput onesKey 1 (by decide : 15 ≤ 15*1+1) 0 (fun _ => -3) 0 0 =
      ⟨3, 2, by decide, by decide⟩ := by
  decide +kernel

#print axioms exampleMatrix
#print axioms exampleTarget
#print axioms exampleSuffix
#print axioms exampleState
#print axioms repeated
#print axioms unitInput
#print axioms onesKey
#print axioms projectOff_zero
#print axioms projectOn_zero
#print axioms reader_empty
#print axioms suffixLift_full
#print axioms dependent_column
#print axioms rectangular_parameters
#print axioms rectangular_shifts
#print axioms width_boundary
#print axioms repeated_column
#print axioms shear_boundary
#print axioms shear_width_boundary
#print axioms shear_center_boundary

end Examples
end CVPRelease.RationalChart
