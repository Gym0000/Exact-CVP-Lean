import ReleaseSpec
import ExactCVP.ReleaseWireInput
import ExactCVP.ReleaseWireOutput
import ExactCVP.ReleaseWireBounds

/-!
# Soundness of the public CVP wire format

The integer, rational and rectangular encoders recover their arguments.
The two dimension fields distinguish shapes even for an empty matrix.
Here we relate those bit-string results to the actual tagged buffers in
`Spec.Stores`. The header provides the size parameter for `InputBounds`.
-/

namespace CVPRelease.Wire

open Spec LinftySVP.Algorithm

variable {m n p r : ℕ} {B : Basis m n} {C : Basis p r}
  {t : Fin m → ℚ} {s : Fin p → ℚ} {u : Memory}

/-- The length in cell zero is the number of observed bits. -/
theorem stores_length {xs : List Bool} (h : Stores u xs) :
    (u 0).toNat = xs.length := by
  rw [← h.2, readBits, List.length_ofFn]

/-- A memory representing two CVP inputs determines a common shape and all their data. -/
theorem stores_cvpBits_recover (hB : Stores u (cvpBits B t)) (hC : Stores u (cvpBits C s)) :
    m = p ∧ n = r ∧ HEq B C ∧ HEq t s :=
  cvpBits_recover (stores_unique hB hC)

/-- Loading the public input cannot identify two different CVP instances. -/
theorem loadBits_cvpBits_recover (h : loadBits (cvpBits B t) = loadBits (cvpBits C s)) :
    m = p ∧ n = r ∧ HEq B C ∧ HEq t s :=
  cvpBits_recover (loadBits_injective h)

/-- The observed input header bounds all integer widths and the number of fractions. -/
theorem stores_cvpBits_bounds (h : Stores u (cvpBits B t)) :
    InputBounds B t (u 0).toNat := by
  rw [stores_length h]
  exact cvpBits_bounds B t

/-- Success alone implies unique coefficients and excludes failure, including at rank zero. -/
theorem stores_success_unique (h : ∃ z : Coeff n, Stores u (answer z)) :
    (∃! z : Coeff n, Stores u (answer z)) ∧ ¬ Stores u [false] := by
  obtain ⟨z, hz⟩ := h
  exact ⟨⟨z, hz, fun _ hw => stores_answer_unique hw hz⟩, stores_answer_not_failure hz⟩

end CVPRelease.Wire
