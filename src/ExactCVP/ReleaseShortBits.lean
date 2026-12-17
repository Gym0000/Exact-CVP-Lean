import ExactCVP.ReleaseWire
import ExactCVP.ReleaseGridMatrix
import CVPBase.Arithmetic.SquaredDistance
import Mathlib
import ExactCVP.ReleaseShortBitsCVP
import ExactCVP.ReleaseShortBitsSharp

/-!
# Explicit bounds for the public SVP and CVP replies

For input length `l`, both `shortest_answer_length` and `nearest_answer_length`
bound the entire successful reply by `cap l = l ^ 2`. When the rank is known
the corresponding `_rank` theorems give `n * l + 1`. Each complete signed
field fits in `l` bits and its magnitude fits in `l / 2` bits. For a general
point of norm at most `2 ^ u`, `point_size_le` gives `l / 2 + u` magnitude
bits from the basis wire alone. `point_size_le_zpow` allows negative exponents.

`no_magnitude_polynomial` shows why a polynomial must bound bit lengths.
Even at rank two the absolute values can grow exponentially.

The header tests below concern the exact correctness predicates used in
`Spec.ExactSVP` and `Spec.ExactCVP`. They need no output validity premise.
-/

namespace CVPRelease.ShortBits

open Spec

/-- A polynomial certificate for the computable cap, including its leading constant. -/
theorem cap_polynomial :
    ∃ p : Polynomial ℕ, p.natDegree = 2 ∧ p.leadingCoeff = 1 ∧ ∀ l, cap l = p.eval l := by
  refine ⟨Polynomial.X ^ 2, Polynomial.natDegree_X_pow _, Polynomial.leadingCoeff_X_pow _, ?_⟩
  intro l
  simp [cap_eq]

theorem cap_mono : Monotone cap := fun _ _ h => Nat.mul_le_mul h h

variable {m n : ℕ} {A : Basis m n} {t : Fin m → ℚ} {src dst : LinftySVP.Algorithm.Memory}

/-- The actual self-delimiting integer encoding of any shortest coefficient. -/
theorem shortest_encode_length (hA : LinearIndependent ℚ A.col) {z : Coeff n}
    (hz : Shortest A z) (j : Fin n) :
    (CVPBase.Encoding.encode [z j]).length ≤ (svpBits A).length := by
  rw [Wire.encode_length_cons]
  exact shortest_field_le A hA hz j

/-- The same single-field guarantee holds for every nearest tuple. -/
theorem nearest_encode_length (hA : LinearIndependent ℚ A.col) {z : Coeff n}
    (hz : Nearest A t z) (j : Fin n) :
    (CVPBase.Encoding.encode [z j]).length ≤ (cvpBits A t).length := by
  rw [Wire.encode_length_cons]
  exact nearest_field_le A t hA hz j

/-- The cap may be computed from the input header. An oversized output
cannot represent any shortest answer, even when the output is arbitrary. -/
theorem reject_long_svp (hA : LinearIndependent ℚ A.col)
    (input : Stores src (svpBits A)) (long : cap (src 0).toNat < (dst 0).toNat) :
    ¬ ∃ z, Stores dst (answer z) ∧ Shortest A z := by
  rintro ⟨z, out, hz⟩
  rw [Wire.stores_length input, Wire.stores_length out] at long
  exact long.not_ge (shortest_answer_length A hA hz)

/-- The analogous header test preserves every correct CVP reply, including
the single success bit of the empty tuple. -/
theorem reject_long_cvp (hA : LinearIndependent ℚ A.col)
    (input : Stores src (cvpBits A t)) (long : cap (src 0).toNat < (dst 0).toNat) :
    ¬ ∃ z, Stores dst (answer z) ∧ Nearest A t z := by
  rintro ⟨z, out, hz⟩
  rw [Wire.stores_length input, Wire.stores_length out] at long
  exact long.not_ge (nearest_answer_length A t hA hz)

private theorem trial_cap_iff (S : LinftySVP.Algorithm.Program) (xs : List Bool) (T : ℕ)
    (total good : LinftySVP.Algorithm.Memory → Prop)
    (h : ∀ u, good u → (u 0).toNat ≤ cap xs.length) :
    Trial S xs T total good ↔
      Trial S xs T total (fun u => (u 0).toNat ≤ cap xs.length ∧ good u) := by
  have eq : good = (fun u => (u 0).toNat ≤ cap xs.length ∧ good u) := by
    funext u
    exact propext ⟨fun hu => ⟨h u hu, hu⟩, And.right⟩
  exact iff_of_eq (congrArg (Trial S xs T total) eq)

/-- Adding the length inequality to the SVP success event preserves the
trial proposition for the same program, time and space bounds. -/
theorem svp_trial_iff (hA : LinearIndependent ℚ A.col) (S : LinftySVP.Algorithm.Program) (T : ℕ) :
    Trial S (svpBits A) T (fun _ => True)
      (fun u => ∃ z, Stores u (answer z) ∧ Shortest A z) ↔
    Trial S (svpBits A) T (fun _ => True)
      (fun u => (u 0).toNat ≤ cap (svpBits A).length ∧
        ∃ z, Stores u (answer z) ∧ Shortest A z) := by
  apply trial_cap_iff
  rintro u ⟨z, out, hz⟩
  rw [Wire.stores_length out]
  exact shortest_answer_length A hA hz

/-- The CVP success event can also include the length inequality. The
separate total-output obligation is unchanged. -/
theorem cvp_trial_iff (hA : LinearIndependent ℚ A.col) (S : LinftySVP.Algorithm.Program) (T : ℕ) :
    Trial S (cvpBits A t) T (CVPOutput n)
      (fun u => ∃ z, Stores u (answer z) ∧ Nearest A t z) ↔
    Trial S (cvpBits A t) T (CVPOutput n)
      (fun u => (u 0).toNat ≤ cap (cvpBits A t).length ∧
        ∃ z, Stores u (answer z) ∧ Nearest A t z) := by
  apply trial_cap_iff
  rintro u ⟨z, out, hz⟩
  rw [Wire.stores_length out]
  exact nearest_answer_length A t hA hz

end CVPRelease.ShortBits
