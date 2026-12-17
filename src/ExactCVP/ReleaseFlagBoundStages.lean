import ExactCVP.ReleaseFlagBoundStep

/-!
# Public stage and query bounds

All powers in these interfaces have the same base, determined by the
original input. The sharper formulas remain available separately.
-/

namespace CVPRelease.FlagBound

open Spec Spine CVPBase CVPBase.Distance RationalChart
open FlagStep (Changes run queryAt step update)
open Projector (squares)
open LinftySVP.Algorithm (bits Memory)
open SVPBoost (greedy Tie Tape)
open scoped Matrix

variable {m n B : ℕ} {A : Basis m n} {cs : Changes n}

/-- State at a cut. Stage zero is included without assuming input reduction. -/
structure StageBounds (A : Basis m n) (B k : ℕ) (s : LLLState m n) : Prop where
  represents : s.Represents A
  unimodular : |s.change.det| = 1
  reduced : 0 < k → IsSizeReduced s.basis
  gsBound : ∀ j, squares s.basis j ≤ (m : ℚ) * ((2 : ℚ) ^ B) ^ 2
  normSq : ∀ j, s.basis.col j ⬝ᵥ s.basis.col j ≤ ((2 : ℚ) ^ radius m n B) ^ 2
  norm : ∀ j, ‖CVP.FixedMoves.point A (s.change.col j)‖ ≤ (2 : ℝ) ^ radius m n B
  entry : ∀ r j, |s.basis r j| ≤ (2 : ℚ) ^ radius m n B
  leastDen : s.basis.den = A.den
  den : ∀ r j, (s.basis r j).den ∣ denominator A 0
  basis : ∀ r j, Fits (scale m n B ^ 3) (s.basis r j)
  change : ∀ r j, 2 * bits (s.change r j) + 2 ≤ scale m n B ^ 3
  basisLength : (svpBits s.basis).length ≤ scale m n B ^ 5
  changeLength : (CVPBase.Encoding.encode (rows s.change)).length ≤ scale m n B ^ 5
  gs : ∀ j, (∀ r, Fits (scale m n B ^ 6) (Exact.gs s.basis j r)) ∧
    Fits (scale m n B ^ 6) (squares s.basis j)
  projected : ∀ l ≤ n, ∀ r j, Fits (scale m n B ^ 6) (Projector.image s.basis l r j)

theorem Accepted.stage (h : Accepted A cs) (hA : LinearIndependent ℚ A.col)
    (ha : ∀ r j, Fits B (A r j)) (k : ℕ) : StageBounds A B k (run A cs k) := by
  have hp : projectionBits m n B ≤ scale m n B ^ 6 :=
    (Nat.le_add_right _ 2).trans (projection_sixth m n B)
  refine ⟨h.represents hA k, FlagStep.run_unimodular A cs (fun j _ => h.det j),
    run_sizeReduced A cs, h.gs_bound ha k, h.column_sq ha k, h.column_norm ha k,
    h.entry_abs ha k, h.den_eq k, entry_den_dvd A cs k, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun r j => (h.basis_fits ha k r j).mono
      ((Nat.le_add_right _ 2).trans (basis_cubic m n B))
  · exact fun r j => (Nat.add_le_add_right (Nat.mul_le_mul_left 2
      (h.change_bits hA ha k r j)) 2).trans (change_cubic m n B)
  · have hw := stage_wire_fifth m n B
    exact (wire_le le_rfl (h.basis_fits ha k)).trans (by omega)
  · rw [signedLength_wire]
    exact (signedLength_le le_rfl (h.change_bits hA ha k)).trans (change_wire_fifth m n B)
  · intro j
    obtain ⟨hg, hs⟩ := h.gs_fits hA ha k j
    exact ⟨fun r => (hg r).mono hp, hs.mono hp⟩
  · intro l hl r j
    have hb := h.projections hA ha k (t := 0) (fun _ => zero_fits m n B)
    exact (hb.column l hl (Pick.offset l j) r).mono hp

/-- All data at an actual query. The comparison and greedy fields work
even when the proposed tuple differs from the transcript witness. -/
structure QueryBounds (A : Basis m n) (cs : Changes n) (B : ℕ) (i : Fin n) : Prop where
  legal : 0 < n - i.val ∧ LinearIndependent ℚ (queryAt A cs i).col
  fields : ∀ r j, Fits (scale m n B ^ 6) (queryAt A cs i r j)
  length : (svpBits (queryAt A cs i)).length ≤ scale m n B ^ 8
  compared : ∀ z, squared (queryAt A cs i) 0 z ≤ squares (run A cs i.val).basis i →
    (∀ j, 2 * bits (z j) + 2 ≤ scale m n B ^ 8) ∧ (answer z).length ≤ scale m n B ^ 9
  selected : ∀ (tie : Tie (n - i.val)) (xs : Tape (n - i.val)),
    let z := greedy (run A cs i.val).basis i tie xs
    z ≠ 0 ∧ squared (queryAt A cs i) 0 z ≤ squares (run A cs i.val).basis i ∧
      (∀ j, 2 * bits (z j) + 2 ≤ scale m n B ^ 8) ∧ (answer z).length ≤ scale m n B ^ 9
  decoded : ∀ g : Memory,
    let Q := queryAt A cs i
    let cap := ShortBits.cap (svpBits Q).length
    let reply := Decode.reply (n - i.val) cap g
    (¬ Decode.Accepts (n - i.val) cap g → reply = none ∧
      ∀ tie z, SVPBoost.update Q tie z reply = z) ∧
    (∀ z, reply = some z → (answer z).length ≤ scale m n B ^ 16 ∧
      ∀ j, 2 * bits (z j) + 3 ≤ scale m n B ^ 16)
  pivot : ∀ r j, bits (cs i r j) ≤ scale m n B ^ 8
  raw : ∀ r j, Fits (2 * scale m n B ^ 8) (update (run A cs i.val).basis i (cs i) r j)
  pass : ∀ r j, 2 * bits ((lllReducePass (update (run A cs i.val).basis i (cs i))).2 r j)
    + 2 ≤ 2 * scale m n B ^ 10
  change : ∀ r j, 2 * bits ((step (run A cs i.val).basis i (cs i)).change r j)
    + 2 ≤ scale m n B ^ 5

theorem Accepted.query (h : Accepted A cs) (hA : LinearIndependent ℚ A.col)
    (ha : ∀ r j, Fits B (A r j)) (i : Fin n) : QueryBounds A cs B i := by
  have compared (z : Coeff (n - i.val))
      (hz : squared (queryAt A cs i) 0 z ≤ squares (run A cs i.val).basis i) :
      (∀ j, 2 * bits (z j) + 2 ≤ scale m n B ^ 8) ∧ (answer z).length ≤ scale m n B ^ 9 := by
    have hc := h.compared_bits hA ha i hz
    exact ⟨fun j => (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hc j)) 2).trans
      (coeff_eighth m n B), (ShortBits.answer_length_of_size (z := z) hc).trans
        ((Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.sub_le n i.val)) _).trans
          (answer_ninth m n B))⟩
  refine ⟨h.legal hA i, (h.stage hA ha i.val).projected _ i.isLt.le, ?_, compared,
    ?_, ?_, ?_, ?_, h.pass_bits hA ha i, h.step_bits hA ha i⟩
  · have hw := query_eighth m n B
    exact (h.query_length hA ha i).trans (by omega)
  · intro tie xs
    obtain ⟨nz, hz, _⟩ := h.greedy_bits hA ha i tie xs
    exact ⟨nz, hz, compared _ hz⟩
  · intro g
    obtain ⟨no, yes⟩ := h.raw_reply hA ha i g
    refine ⟨no, fun z hz => ?_⟩
    have hw := raw_sixteenth m n B
    exact ⟨((yes z hz).1).trans hw, fun j => ((yes z hz).2 j).trans hw⟩
  · exact fun r j => (h.pivot_bits hA ha i r j).trans
      ((Nat.le_add_right _ 2).trans (coeff_eighth m n B))
  · exact fun r j => (h.update_fits hA ha i r j).mono
      ((Nat.le_add_right _ 2).trans (update_eighth m n B))

end CVPRelease.FlagBound
