import ExactCVP.ReleaseFlagBoundPivot

/-!
# Fixed degrees in the original input parameters

The degree depends on the kind of field, never on the stage or on
the number of successful queries. The extra two in the parameter
covers empty shapes and the wire header.
-/

namespace CVPRelease.FlagBound

/-- Single size parameter for explicit power bounds. -/
def scale (m n B : ℕ) : ℕ := m + n + B + 2

variable (m n B : ℕ)

theorem scale_pos : 0 < scale m n B := Nat.succ_pos _

theorem basis_cubic : basisBits m n B + 2 ≤ scale m n B ^ 3 := by
  unfold basisBits radius scale
  ring_nf
  omega

theorem change_cubic : 2 * changeBits m n B + 2 ≤ scale m n B ^ 3 := by
  unfold changeBits halfWire radius scale
  ring_nf
  omega

/-- Separate the coefficient of the stage width from the constant part
of the bordered determinant bound. Each has degree at most three. -/
theorem projection_sixth : projectionBits m n B + 2 ≤ scale m n B ^ 6 := by
  let a := (n + 1) ^ 2 + (n + 1) * m + 3
  let c := 2 * (n + 1) * (m * (n + 1) + 1)
  have hac : a + c ≤ scale m n B ^ 3 := by
    unfold a c scale
    ring_nf
    omega
  have hb := basis_cubic m n B
  have h1 : 1 ≤ scale m n B ^ 3 := Nat.pow_pos (scale_pos m n B)
  calc
    _ = a + c * basisBits m n B := by
      rw [projectionBits, ProjectionBits.poly_eq]
      unfold a c
      ring
    _ ≤ a * scale m n B ^ 3 + c * scale m n B ^ 3 :=
      Nat.add_le_add (Nat.le_mul_of_pos_right _ h1) (Nat.mul_le_mul_left _ (by omega))
    _ = (a + c) * scale m n B ^ 3 := (Nat.add_mul ..).symm
    _ ≤ scale m n B ^ 3 * scale m n B ^ 3 := Nat.mul_le_mul_right _ hac
    _ = _ := (pow_add _ 3 3).symm

/-- The same estimate pays for either the wire or the signed field of
a coefficient with an extra dyadic radius. -/
theorem wire_power (b : ℕ) :
    wireBits m n b + 2 * radius m n B + 2 ≤ scale m n B ^ 2 * (b + 2) := by
  have sq : 4 * m * n ≤ scale m n B ^ 2 := by
    have h : 4 * m * n ≤ (m + n) ^ 2 := by
      zify
      nlinarith [sq_nonneg ((m : ℤ) - n)]
    exact h.trans (Nat.pow_le_pow_left (by unfold scale; omega) _)
  have rest : 2 * (m + n + 2) + 4 * m * n + 2 * radius m n B + 2 ≤
      scale m n B ^ 2 * 2 := by
    unfold radius scale
    ring_nf
    omega
  calc
    _ = 4 * m * n * b + (2 * (m + n + 2) + 4 * m * n + 2 * radius m n B + 2) := by
      unfold wireBits halfWire
      ring
    _ ≤ scale m n B ^ 2 * b + scale m n B ^ 2 * 2 :=
      Nat.add_le_add (Nat.mul_le_mul_right _ sq) rest
    _ = _ := (Nat.mul_add ..).symm

theorem stage_wire_fifth :
    wireBits m n (basisBits m n B) + 2 * radius m n B + 2 ≤ scale m n B ^ 5 :=
  (wire_power m n B _).trans ((Nat.mul_le_mul_left _ (basis_cubic m n B)).trans_eq
    (pow_add _ 2 3).symm)

theorem change_wire_fifth : n * (n * (2 * changeBits m n B + 2)) ≤ scale m n B ^ 5 := by
  have hn : n ≤ scale m n B := by unfold scale; omega
  rw [← Nat.mul_assoc]
  exact (Nat.mul_le_mul (Nat.mul_le_mul hn hn) (change_cubic m n B)).trans_eq
    (by rw [← sq, ← pow_add])

theorem query_eighth :
    queryBits m n B + 2 * radius m n B + 2 ≤ scale m n B ^ 8 :=
  (wire_power m n B _).trans ((Nat.mul_le_mul_left _ (projection_sixth m n B)).trans_eq
    (pow_add _ 2 6).symm)

theorem coeff_eighth : 2 * coeffBits m n B + 2 ≤ scale m n B ^ 8 := by
  have h := query_eighth m n B
  unfold queryBits wireBits radius at h
  unfold coeffBits
  omega

theorem answer_ninth : n * (2 * coeffBits m n B + 2) + 1 ≤ scale m n B ^ 9 := by
  have hs : n + 1 ≤ scale m n B := by unfold scale; omega
  calc
    _ ≤ (n + 1) * (2 * coeffBits m n B + 2) := by rw [Nat.succ_mul n]; omega
    _ ≤ scale m n B * scale m n B ^ 8 := Nat.mul_le_mul hs (coeff_eighth m n B)
    _ = _ := (pow_succ' _ 8).symm

theorem raw_sixteenth : queryBits m n B ^ 2 ≤ scale m n B ^ 16 := by
  have h := query_eighth m n B
  exact (Nat.pow_le_pow_left (by omega : queryBits m n B ≤ scale m n B ^ 8) 2).trans_eq
    (pow_mul _ 8 2).symm

#print axioms scale

end CVPRelease.FlagBound
