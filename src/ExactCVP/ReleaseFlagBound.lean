import ExactCVP.ReleaseFlagStep
import ExactCVP.ReleasePivot
import ExactCVP.ReleaseSVPBoost
import ExactCVP.ReleaseProjectionBits
import ExactCVP.ReleaseFlagBoundBoundary

/-!
# Deterministic bit bounds for a greedy HKZ pass

* `uniform` uses only the original independent input, its field widths,
  and the first-column comparison on each actual projected query.
* `widths` exposes the individual field sizes. For `S = m + n + B + 2`,
  stage fields and accumulated changes fit `S^3`, complete encodings fit
  `S^5`, projected fields fit `S^6`, and query wires and pivot words fit
  `S^8`. These degrees do not depend on how many queries were answered.
* `all_tapes` constructs the greedy transcript and discharges every
  comparison on arbitrary tapes, including failed and empty tapes.
  `next_query` is the corresponding interface for an unfinished history.
* `Accepted.raw_selection` connects the arithmetic bounds to the capped
  decoder. An invalid observation is skipped. No bound is required on
  the contents of unparsed guest memory.

The argument first preserves a common squared GS bound, then uses size
reduction to control the new columns. Their denominators divide the
original common denominator. The coordinates of those columns are
bounded on the original basis throughout. This is an arithmetic result
with no machine cost or probabilistic success premise.
-/

namespace CVPRelease.FlagBound

open Spec CVPBase CVPBase.Distance
open Spine (Fits)
open FlagStep (Changes run queryAt)
open Projector (squares)
open SVPBoost (Tie greedy)
open LinftySVP.Algorithm (bits Memory)

variable {m n B : ℕ} {A : Basis m n} {cs : Changes n}

/-- Every stage, including the initial and saturated states, and every
actual projected query obey the same original-input bounds. -/
theorem uniform (hA : LinearIndependent ℚ A.col) (ha : ∀ r j, Fits B (A r j))
    (hc : ∀ i : Fin n, ∃ z : Coeff (n - i.val), cs i = Pivot.pivot z ∧ z ≠ 0 ∧
      squared (Projector.image (run A cs i.val).basis i.val) 0 z ≤
        squares (run A cs i.val).basis i) :
    (∀ k, StageBounds A B k (run A cs k)) ∧ ∀ i, QueryBounds A cs B i := by
  have h : Accepted A cs := hc
  exact ⟨h.stage hA ha, h.query hA ha⟩

/-- Direct binary sizes of both rational fields, every accumulated
integer word, the query fields, and the entire suffix pivot. -/
theorem widths (hA : LinearIndependent ℚ A.col) (ha : ∀ r j, Fits B (A r j))
    (h : Accepted A cs) :
    let S := scale m n B
    (∀ k, let s := run A cs k
      (∀ r j, (s.basis r j).num.natAbs.size ≤ S ^ 3 ∧ (s.basis r j).den.size ≤ S ^ 3) ∧
      (∀ r j, (s.change r j).natAbs.size ≤ S ^ 3) ∧
      (svpBits s.basis).length ≤ S ^ 5 ∧ (CVPBase.Encoding.encode (rows s.change)).length ≤ S ^ 5) ∧
    (∀ i, let Q := queryAt A cs i
      (∀ r j, (Q r j).num.natAbs.size ≤ S ^ 6 ∧ (Q r j).den.size ≤ S ^ 6) ∧
      (svpBits Q).length ≤ S ^ 8 ∧ ∀ r j, (cs i r j).natAbs.size ≤ S ^ 8) := by
  obtain ⟨stages, queries⟩ := uniform hA ha h
  constructor
  · intro k
    have s := stages k
    refine ⟨fun r j => (s.basis r j).size, ?_, s.basisLength, s.changeLength⟩
    intro r j
    have hw := s.change r j
    change bits _ ≤ _
    omega
  · intro i
    have q := queries i
    exact ⟨fun r j => (q.fields r j).size, q.length, q.pivot⟩

/-- A complete deterministic path with no restriction on the tape provider.
Even the actual chosen coefficient tuple and its signed encoding are bounded. -/
theorem all_tapes (hA : LinearIndependent ℚ A.col) (ha : ∀ r j, Fits B (A r j))
    (f : Choices m n) :
    let cs := transcript A f
    (∀ k, run A cs k = follow A f k ∧ StageBounds A B k (follow A f k)) ∧
    ∀ i : Fin n, let M := (follow A f i.val).basis
      let p := f i M
      let z := greedy M i p.1 p.2
      QueryBounds A cs B i ∧ cs i = Pivot.pivot z ∧ z ≠ 0 ∧
      squared (queryAt A cs i) 0 z ≤ squares M i ∧
      (∀ j, 2 * bits (z j) + 2 ≤ scale m n B ^ 8) ∧ (answer z).length ≤ scale m n B ^ 9 := by
  have h := transcript_accepted hA f
  constructor
  · intro k
    exact ⟨run_transcript A f k, run_transcript A f k ▸ h.stage hA ha k⟩
  · intro i M p z
    have q := h.query hA ha i
    have winner := q.selected p.1 p.2
    rw [run_transcript A f i.val] at winner
    exact ⟨q, rfl, winner⟩

/-- Success gives a sharper signed-field budget. It applies to every
shortest tuple, including ties that were not selected. -/
theorem Accepted.shortest_bits (h : Accepted A cs) (hA : LinearIndependent ℚ A.col)
    (ha : ∀ r j, Fits B (A r j)) (i : Fin n) {z : Coeff (n - i.val)}
    (hz : Shortest (queryAt A cs i) z) :
    (∀ j, 2 * bits (z j) + 2 ≤ queryBits m n B) ∧
    (answer z).length ≤ (n - i.val) * queryBits m n B + 1 := by
  have hq := (h.legal hA i).2
  have hw := h.query_length hA ha i
  exact ⟨fun j => (ShortBits.shortest_field_le _ hq hz j).trans hw,
    (ShortBits.shortest_answer_length_rank _ hq hz).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ hw) _)⟩

/-- A winner on any list of raw memories is either a unit fallback
or a decoded, accepted record. Both have the same signed-field budget.
Every losing decoded tuple still fits the larger decoder cap. -/
theorem Accepted.raw_selection (h : Accepted A cs) (hA : LinearIndependent ℚ A.col)
    (ha : ∀ r j, Fits B (A r j)) (i : Fin n) (tie : Tie (n - i.val)) (gs : List Memory) :
    let Q := queryAt A cs i
    let cap := ShortBits.cap (svpBits Q).length
    let xs := gs.map (Decode.reply (n - i.val) cap)
    let z := greedy (run A cs i.val).basis i tie xs
    z ≠ 0 ∧ squared Q 0 z ≤ squares (run A cs i.val).basis i ∧
    (∀ j, 2 * bits (z j) + 2 ≤ queryBits m n B) ∧
    (answer z).length ≤ (n - i.val) * queryBits m n B + 1 ∧
    ((∃ j, z = SVPBoost.unit j) ∨
      ∃ g ∈ gs, Decode.Accepts (n - i.val) cap g ∧ Decode.reply (n - i.val) cap g = some z) ∧
    ∀ y, some y ∈ xs → (answer y).length ≤ scale m n B ^ 16 := by
  intro Q cap xs z
  obtain ⟨nz, hz, words, total⟩ := h.greedy_bits hA ha i tie xs
  refine ⟨nz, hz, words, total, ?_, ?_⟩
  · have pos := (h.legal hA i).1
    rcases SVPBoost.raw_source Q pos tie gs with eq | ⟨g, hg, valid, reply, _⟩
    · obtain ⟨j, col⟩ := (SVPBoost.fallback_spec Q pos tie).1
      exact Or.inl ⟨j, eq.trans col⟩
    · exact Or.inr ⟨g, hg, valid, reply⟩
  · intro y hy
    obtain ⟨g, _, reply⟩ := List.mem_map.mp hy
    exact (((h.query hA ha i).decoded g).2 y reply).1

-- Numerical budgets, path constructors, and their executable dependencies.
#print axioms radius
#print axioms basisBits
#print axioms halfWire
#print axioms wireBits
#print axioms changeBits
#print axioms signedLength
#print axioms projectionBits
#print axioms queryBits
#print axioms coeffBits
#print axioms scale
#print axioms updateBits
#print axioms pad
#print axioms Choices
#print axioms choose
#print axioms follow
#print axioms transcript
#print axioms FlagStep.run
#print axioms FlagStep.queryAt
#print axioms Pivot.pivot
#print axioms SVPBoost.greedy
#print axioms Projector.image

-- Invariants and public theorems.
#print axioms Accepted
#print axioms Through
#print axioms StageBounds
#print axioms QueryBounds
#print axioms block_eq_embed
#print axioms update_eq
#print axioms Accepted.det
#print axioms Accepted.represents
#print axioms Accepted.legal
#print axioms accepted_of_greedy
#print axioms step_squares_le
#print axioms Accepted.squares_le
#print axioms run_sizeReduced
#print axioms column_sq_eq
#print axioms reduced_column_sq_le
#print axioms input_column_sq_le
#print axioms Accepted.gs_bound
#print axioms radius_sq
#print axioms Accepted.column_sq
#print axioms change_column
#print axioms point_norm_le
#print axioms Accepted.column_norm
#print axioms Accepted.entry_abs
#print axioms Accepted.change_size
#print axioms sum_den_dvd
#print axioms mul_den_dvd
#print axioms run_den_dvd
#print axioms entry_den_dvd
#print axioms Accepted.den_eq
#print axioms denominator_le
#print axioms fits_of_abs_den
#print axioms Accepted.basis_fits
#print axioms wire_le
#print axioms halfWire_le
#print axioms Accepted.change_bits
#print axioms signedLength_eq
#print axioms signedLength_wire
#print axioms signedLength_le
#print axioms zero_fits
#print axioms Accepted.projections
#print axioms Accepted.gs_fits
#print axioms Accepted.query_projections
#print axioms Accepted.query_fits
#print axioms Accepted.query_length
#print axioms Accepted.compared_bits
#print axioms Accepted.pivot_witness
#print axioms Accepted.greedy_bits
#print axioms Accepted.raw_reply
#print axioms xgcd_bound
#print axioms bezout_bound
#print axioms prefix_bounds
#print axioms completion_bound
#print axioms pivot_bits
#print axioms Accepted.pivot_bits
#print axioms scale_pos
#print axioms basis_cubic
#print axioms change_cubic
#print axioms projection_sixth
#print axioms wire_power
#print axioms stage_wire_fifth
#print axioms change_wire_fifth
#print axioms query_eighth
#print axioms coeff_eighth
#print axioms answer_ninth
#print axioms raw_sixteenth
#print axioms Accepted.coordinate_bits
#print axioms Accepted.between
#print axioms Accepted.step_bits
#print axioms block_bits
#print axioms Accepted.block_bits
#print axioms mul_entry_abs
#print axioms raw_coordinates
#print axioms Accepted.update_fits
#print axioms update_eighth
#print axioms Accepted.pass_bits
#print axioms Accepted.stage
#print axioms Accepted.query
#print axioms run_pad
#print axioms Through.accepted_pad
#print axioms Through.stage
#print axioms next_query
#print axioms run_transcript
#print axioms transcript_accepted
#print axioms uniform
#print axioms widths
#print axioms all_tapes
#print axioms Accepted.shortest_bits
#print axioms Accepted.raw_selection

-- Kernel-checked boundaries.
#print axioms Boundary.empty
#print axioms Boundary.misses
#print axioms Boundary.matrix_fits
#print axioms Boundary.first_miss
#print axioms Boundary.missed_score
#print axioms Boundary.failed_pass
#print axioms Boundary.successful_selection
#print axioms Boundary.twice
#print axioms Boundary.unfinished
#print axioms Boundary.diagonal_full
#print axioms Boundary.diagonal_fits
#print axioms Boundary.equality_case
#print axioms Boundary.singular_future

end CVPRelease.FlagBound
