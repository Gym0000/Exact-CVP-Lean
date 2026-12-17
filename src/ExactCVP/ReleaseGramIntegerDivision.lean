import ExactCVP.ReleaseGramIntegerProjection

/-!
# Exact signed division in the fraction-free update

First cross-multiply the residual recurrence using an independently
constructed integral output. Only after this equality is established
do we evaluate the Euclidean division in the program.
-/

namespace CVPRelease.GramInteger

open GramCore CVPBase RationalChart
open scoped Matrix

variable {m n : ℕ} {d e : ℤ} {v x y z : Column m}

/-- An integer certificate for the update of one whole column.
Here `x` is the original input, `y` its old value, and `z` its new value. -/
structure ExactUpdate (d e : ℤ) (v x y z : Column m) : Prop where
  positive : 0 < d
  numerator : ∀ r, e * y r - dot v x * v r = d * z r

theorem ExactUpdate.dvd (h : ExactUpdate d e v x y z) (r : Fin m) :
    d ∣ e * y r - dot v x * v r :=
  ⟨z r, h.numerator r⟩

theorem ExactUpdate.remainder (h : ExactUpdate d e v x y z) (r : Fin m) :
    (e * y r - dot v x * v r) % d = 0 :=
  Int.emod_eq_zero_of_dvd (h.dvd r)

theorem ExactUpdate.quotient (h : ExactUpdate d e v x y z) (r : Fin m) :
    blend d e (dot v x) (y r) (v r) = z r := by
  rw [blend, h.numerator, Int.mul_ediv_cancel_left _ h.positive.ne']

theorem ExactUpdate.project_eq (h : ExactUpdate d e v x y z) :
    project d e v x y = z := funext h.quotient

variable {A : Data m n} {i : Fin n}

/-- Cross-multiplication over the rationals proves an equality of integers.
In particular, the new scale is obtained before any division takes place. -/
theorem Scaled.cross_mul (hv : Scaled A i.isLt.le (A i) v)
    (hA : LinearIndependent ℚ (basis A).col)
    (hd : (d : ℚ) = prefixGramDet (basis A) i.val i.isLt.le)
    (hy : Scaled A i.isLt.le x y) (hz : Scaled A i.isLt x z) :
    ExactUpdate d (dot v (A i)) v x y z := by
  constructor
  · have hp := prefix_pos hA i.isLt.le
    rw [← hd] at hp
    exact_mod_cast hp
  intro r
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_mul, hy.apply, cast_apply v,
    hv.pivot, Pi.smul_apply, smul_eq_mul, hd, hz.apply, projectOff_succ, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, hv.dot_eq_mul_coordinate hA x, hv.diagonal]
  ring

/-- This theorem discharges both divisibility and correctness of `project`
for an arbitrary additional integer vector. No output witness is requested. -/
theorem Scaled.update (hv : Scaled A i.isLt.le (A i) v)
    (hA : LinearIndependent ℚ (basis A).col)
    (hd : (d : ℚ) = prefixGramDet (basis A) i.val i.isLt.le)
    (hy : Scaled A i.isLt.le x y) :
    let z := project d (dot v (A i)) v x y
    ExactUpdate d (dot v (A i)) v x y z ∧ Scaled A i.isLt x z := by
  obtain ⟨z, hz⟩ := exists_scaled hA i.isLt x
  have h := hv.cross_mul hA hd hy (z := z) hz
  dsimp only
  rw [h.project_eq]
  exact ⟨h, hz⟩

/-- The exact quotient is the determinant of a single bordered matrix at the
new cut, including for negative or zero numerators. -/
theorem Scaled.blend_minor (hv : Scaled A i.isLt.le (A i) v)
    (hA : LinearIndependent ℚ (basis A).col)
    (hd : (d : ℚ) = prefixGramDet (basis A) i.val i.isLt.le)
    (hy : Scaled A i.isLt.le x y) (r : Fin m) :
    blend d (dot v (A i)) (dot v x) (y r) (v r) =
      (border A i.isLt (Pi.single r 1) x).det :=
  (hv.update hA hd hy).2.minor hA r

end CVPRelease.GramInteger
