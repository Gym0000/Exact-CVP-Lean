import ExactCVP.ReleaseRootDigitsProgram

/-!
# Signed inputs and rate-zero bounds for families of actual observations

A wire length pays for the ambient dimension, the column count of an
independent basis, and the rational components. Neither the width of a
raw coefficient nor the growth rate of that width needs a bound on the
number of occurrences. The count enters separately at the list caller.
-/

namespace CVPRelease.RootDigits

open CVP.Parameters
open Spec (Basis Coeff cvpBits)
open FinishRate (rowWidth)
open ScalarBounds (signedBits ratBits)

variable {m d r l a R b n W V Y J : ℕ} {A : Basis m (15*d+r)} {t : Fin m → ℚ} {Q : ℚ}
    {xs : Child A Q n} {zs : List (Coeff (15*d+r))}

/-- The two ways of specifying the incoming signed words agree, including
the one-bit signed representation of zero. -/
theorem rows_signed_iff {ys : List (Coeff l)} :
    Rows Y ys ↔ ∀ y ∈ ys, ∀ j, signedBits (y j) ≤ Y+1 := by
  simp only [Rows, ScalarBounds.signedBits_eq, Nat.add_le_add_iff_right]

/-- A denominator is a positive natural number. Only the numerator needs
a sign, including for a negative target coordinate. -/
theorem fields_iff {x : ℚ} : Spine.Fits W x ↔ signedBits x.num ≤ W+1 ∧ x.den.size ≤ W := by
  rw [CenterBits.fits_iff, ScalarBounds.ratBits_le, ScalarBounds.signedBits_eq,
    Nat.add_le_add_iff_right]

theorem variance_positive (h : Spine.Fits V Q) : 0 < V :=
  (Nat.size_pos.mpr Q.den_pos).trans_le h.size.2

theorem increment_positive (m l n W V J : ℕ) : 2 ≤ increment m l n W V J := by
  rw [increment, LevelBits.growth_eq]
  omega

/-- With signed child words the sign allowance is carried through once. -/
theorem signed (full : LinearIndependent ℚ A.col)
    (ha : ∀ i j, signedBits (A i j).num ≤ W+1 ∧ (A i j).den.size ≤ W)
    (ht : ∀ i, signedBits (t i).num ≤ W+1 ∧ (t i).den.size ≤ W)
    (pos : 0 < Q) (hv : signedBits Q.num ≤ V+1 ∧ Q.den.size ≤ V) (hn : 0 < n)
    (hy : ∀ y ∈ xs, ∀ j, signedBits (y j) ≤ Y+1)
    (hz : zs ∈ (Forest.forest A t Q RecPlan.fair n a R xs).support) :
    ∀ z ∈ zs, ∀ j, signedBits (z j) ≤ Y+1 + increment m (15*d+r) n W V (Forest.depth A Q n+1) := by
  have h := (forest full (fun u j => fields_iff.mpr (ha u j)) (fun u => fields_iff.mpr (ht u))
    pos (fields_iff.mpr hv) hn (rows_signed_iff.mpr hy) hz).2
  rw [Nat.add_right_comm Y 1]
  exact rows_signed_iff.mp h

/-- The executable input scan is dominated by a bound in the signed wire
length, the original parameter, the scale width and the actual child width. -/
theorem wire (full : LinearIndependent ℚ A.col) (hn : 0 < n) (xs : Child A Q n) :
    let L := (cvpBits A t).length
    width A t Q n xs ≤ rowWidth xs + budget L L n L (ratBits Q) := by
  have data := InputBounds.input full t
  exact Nat.add_le_add_left (increment_mono data.rows data.cols le_rfl
    (HeadRate.input_le_wire A t) le_rfl (depth_le A Q hn)) _

theorem total_mono {m' l' n' W' V' : ℕ} (hm : m ≤ m') (hl : l ≤ l') (hn : n ≤ n')
    (hw : W ≤ W') (hv : V ≤ V') : total m l n W V ≤ total m' l' n' W' V' :=
  Nat.add_le_add (Nat.mul_le_mul hl (stepBits_mono hm hl hn hw hv)) (budget_mono hm hl hn hw hv)

/-- With the child built internally, its size hypothesis disappears. -/
theorem program_wire (full : LinearIndependent ℚ A.col) (pos : 0 < Q) (hn : 0 < n)
    (hz : zs ∈ (Forest.program A t Q RecPlan.fair n a R b).support) :
    let L := (cvpBits A t).length
    rowWidth zs ≤ total L L n L (ratBits Q) := by
  have data := InputBounds.input full t
  have scale : Spine.Fits (ratBits Q) Q := CenterBits.fits_iff.mpr le_rfl
  exact (rows_iff.mp (program_width full data.matrix data.target pos scale hn hz)).trans
    (total_mono data.rows data.cols le_rfl le_rfl le_rfl)

section Families

variable {M D T N allowance reps conf : Cost}
    {mat : ∀ i b, Basis (M i b) (15*D i b+T i b)}
    {target : ∀ i b, Fin (M i b) → ℚ} {scale : ℕ → ℕ → ℚ}
    {child : ∀ i b, Child (mat i b) (scale i b) (N i b)}
    {out : ∀ i b, List (Coeff (15*D i b+T i b))}

/-- Actual maximum over arbitrary supported outcomes. The cut, index,
routing bits, shear, child length, allowance and repetition count require
no rate hypotheses. -/
theorem actual_rate (full : ∀ i b, LinearIndependent ℚ (mat i b).col)
    (pos : ∀ i b, 0 < scale i b) (hn : ∀ i b, 0 < N i b)
    (hz : ∀ i b, out i b ∈ (Forest.forest (mat i b) (target i b) (scale i b)
      RecPlan.fair (N i b) (allowance i b) (reps i b) (child i b)).support)
    (wireRate : HasRate (fun i b => (cvpBits (mat i b) (target i b)).length) 0)
    (origRate : HasRate N 0) (scaleRate : HasRate (fun i b => ratBits (scale i b)) 0)
    (childRate : HasRate (fun i b => rowWidth (child i b)) 0) :
    HasRate (fun i b => width (mat i b) (target i b) (scale i b) (N i b) (child i b)) 0 ∧
      HasRate (fun i b => rowWidth (out i b)) 0 ∧
      HasRate (fun i b => rowWidth (out i b) + 1) 0 := by
  have top : HasRate (fun i b => width (mat i b) (target i b) (scale i b)
      (N i b) (child i b)) 0 :=
    (childRate.add (budget_rate wireRate wireRate origRate wireRate scaleRate)).mono
      fun i b => wire (full i b) (hn i b) _
  have h : HasRate (fun i b => rowWidth (out i b)) 0 :=
    top.mono fun i b => from_input (full i b) (pos i b) (hn i b) (hz i b)
  exact ⟨top, h, LinkRate.succ_rate le_rfl h⟩

/-- For the unconditioned program only three numerical inputs need rate
bounds. In particular no restriction is made on confidence. -/
theorem program_rate (full : ∀ i b, LinearIndependent ℚ (mat i b).col)
    (pos : ∀ i b, 0 < scale i b) (hn : ∀ i b, 0 < N i b)
    (hz : ∀ i b, out i b ∈ (Forest.program (mat i b) (target i b) (scale i b)
      RecPlan.fair (N i b) (allowance i b) (reps i b) (conf i b)).support)
    (wireRate : HasRate (fun i b => (cvpBits (mat i b) (target i b)).length) 0)
    (origRate : HasRate N 0) (scaleRate : HasRate (fun i b => ratBits (scale i b)) 0) :
    HasRate (fun i b => rowWidth (out i b) + 1) 0 :=
  LinkRate.succ_rate le_rfl ((total_rate wireRate wireRate origRate wireRate scaleRate).mono
    fun i b => program_wire (full i b) (pos i b) (hn i b) (hz i b))

end Families

#print axioms rows_signed_iff
#print axioms fields_iff
#print axioms variance_positive
#print axioms increment_positive
#print axioms signed
#print axioms wire
#print axioms total_mono
#print axioms program_wire
#print axioms actual_rate
#print axioms program_rate

end CVPRelease.RootDigits
