import ExactCVP.ReleaseLevelBitsArithmetic

/-!
# Uniform fields and the shared reservation

The same entry bound works for the changed basis and the target. Apply
the projection estimate once to this input. Each coordinate then costs
one dot product and one rational division. The squared widths need only
the division. The shared reader scans the blank key at the given cut.
-/

namespace CVPRelease.LevelBits

open CVP.BinaryFiber CVPBase RationalChart Spine

variable {p n d m k W V J : ℕ}

/-- Simultaneous budget for GS entries and squared lengths. -/
def gsBits (p n W J : ℕ) : ℕ := ProjectionBits.poly p n (entryBits n W J)

/-- A natural polynomial of total degree six. Its inputs are the ambient
dimension, column count, two input widths and the level index. -/
def H (p n W V J : ℕ) : ℕ :=
  let E := entryBits n W J
  let G := gsBits p n W J
  dotBits p G E + V + G

/-- The last division is by a positive squared length. -/
theorem coordinate_fits {C : Spec.Basis p n} {u : Fin p → ℚ} {G E : ℕ}
    (hC : LinearIndependent ℚ C.col) (i : Fin n)
    (hg : ∀ r, Fits G (rationalGS C i r)) (hl : Fits G (gsLengthSq C i))
    (hu : ∀ r, Fits E (u r)) :
    Fits (dotBits p G E + G) (gsCoordinate C i u) :=
  div_fits (dot_fits hg hu) hl ((linearIndependent_iff_gsLengthSq_pos C).mp hC i).ne'

variable {B : Spec.Basis p (15*d+m)} {t : Fin p → ℚ} {Q : ℚ}

/-- The width estimate uses no target and works for any variance field. -/
theorem width_fits_of_length (hB : LinearIndependent ℚ B.col) (hV : Fits V Q)
    (M : Maps (15*d) m) (J : ℕ) (hk : k ≤ 15*d+m) (i : Fin k) {G : ℕ}
    (hl : Fits G (gsLengthSq (levelMatrix B M J) (i.castLE hk))) :
    Fits (V + G) (levelWidthSq B M J hk Q i) := by
  rw [levelWidthSq, widthSq_eq]
  exact div_fits hV hl ((linearIndependent_iff_gsLengthSq_pos _).mp
    (levelMatrix_independent B M J hB) _).ne'

/-- Bounds for all rows and all coefficient pairs, including the diagonal
and columns before the row. The cut may lie anywhere from zero to full rank. -/
theorem uniform (hB : LinearIndependent ℚ B.col) (hb : ∀ r j, Fits W (B r j))
    (ht : ∀ r, Fits W (t r)) (hQ : 0 < Q) (hV : Fits V Q)
    (M : Maps (15*d) m) (J : ℕ) (hk : k ≤ 15*d+m) :
    let h := H p (15*d+m) W V J
    let C := levelMatrix B M J
    let q := levelWidthSq B M J hk Q
    (∀ i, Fits h (gsCoordinate C i t)) ∧
      (∀ i j, Fits h (gsCoeff C i j)) ∧ (∀ i, 0 < q i) ∧ ∀ i, Fits h (q i) := by
  intro h C q
  let E := entryBits (15*d+m) W J
  let G := gsBits p (15*d+m) W J
  have hC := levelMatrix_independent B M J hB
  have he := levelMatrix_fits hb M J
  have ht' (r : Fin p) : Fits E (t r) := (ht r).mono (le_entryBits ..)
  obtain ⟨_, hg, hl⟩ := ProjectionBits.uniform hC he ht'
  have hc (i : Fin (15*d+m)) {u : Fin p → ℚ} (hu : ∀ r, Fits E (u r)) :
      Fits h (gsCoordinate C i u) :=
    (coordinate_fits hC i (hg i) (hl i) hu).mono
      (Nat.add_le_add_right (Nat.le_add_right (dotBits p G E) V) G)
  refine ⟨fun i => hc i ht', fun i j => hc i (u := C.col j) (fun r => he r j),
    levelWidthSq_pos B M J hB hk hQ, fun i => ?_⟩
  exact (width_fits_of_length hB hV M J hk i (hl _)).mono
    (Nat.add_le_add_right (Nat.le_add_left V (dotBits p G E)) G)

/-- Discharge the complete arithmetic interface from the original input. -/
theorem fields (hB : LinearIndependent ℚ B.col) (hb : ∀ r j, Fits W (B r j))
    (ht : ∀ r, Fits W (t r)) (hQ : 0 < Q) (hV : Fits V Q)
    (M : Maps (15*d) m) (J : ℕ) (hk : k ≤ 15*d+m) :
    CenterBits.Fields (levelMatrix B M J) hk t (levelWidthSq B M J hk Q)
      (H p (15*d+m) W V J) := by
  obtain ⟨ha, hc, hp, hw⟩ := uniform hB hb ht hQ hV M J hk
  exact CenterBits.Fields.of_all hk ha hc hp hw

/-- Upper bound dual to `RationalReader.le_maximum`, including the empty scan. -/
theorem maximum_le {u : Fin k → ℕ} {b : ℕ} (hu : ∀ i, u i ≤ b) :
    RationalReader.maximum u ≤ b := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [RationalReader.maximum]
    exact max_le (hu _) (ih fun i => hu i.succ)

/-- The single blank-key scan gives exactly the same reservation as the
chart's own scan for any key. Neither rank nor positivity is needed. -/
theorem width_eq (B : Spec.Basis p (15*d+m)) (M : Maps (15*d) m) (J : ℕ)
    (hk : k ≤ 15*d+m) (Q : ℚ) :
    RationalReader.width B hk J Q = widthBits (levelMatrix B M J) hk Q := by
  apply le_antisymm
  · apply maximum_le
    intro i
    have he : levelWidthSq B (RationalReader.blanks d m) J hk Q i =
        levelWidthSq B M J hk Q i := by
      rw [levelWidthSq_eq, levelWidthSq_eq, Shear.T_diag, Shear.T_diag]
    rw [he]
    exact le_widthBits _ hk Q i
  · exact CenterBits.widthBits_le fun i =>
      CenterBits.fits_iff.mpr (RationalReader.enough B hk M J Q i)

/-- Only the blank shear enters the maximum. This sharper bound does not
charge the dot products used for the coefficients and target. -/
theorem width_le_length (hB : LinearIndependent ℚ B.col) (hb : ∀ r j, Fits W (B r j))
    (hV : Fits V Q) (J : ℕ) (hk : k ≤ 15*d+m) :
    RationalReader.width B hk J Q ≤ V + gsBits p (15*d+m) W J := by
  let M := RationalReader.blanks d m
  have hl := ProjectionBits.gsLengthSq_fits (levelMatrix_independent B M J hB)
    (levelMatrix_fits hb M J)
  exact maximum_le fun i => CenterBits.fits_iff.mp
    (width_fits_of_length hB hV M J hk i (hl _))

/-- The computed reservation fits the same field polynomial. -/
theorem width_le (hB : LinearIndependent ℚ B.col) (hb : ∀ r j, Fits W (B r j))
    (hV : Fits V Q) (J : ℕ) (hk : k ≤ 15*d+m) :
    RationalReader.width B hk J Q ≤ H p (15*d+m) W V J :=
  (width_le_length hB hb hV J hk).trans (Nat.add_le_add_right (Nat.le_add_left ..) _)

end CVPRelease.LevelBits
