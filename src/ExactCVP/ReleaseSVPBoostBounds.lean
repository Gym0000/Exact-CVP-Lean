import ExactCVP.ReleaseSVPBoostSelect

/-!
# Bounds that survive arbitrary failure paths

Comparing against every column gives the same field bound as for a shortest
point. This argument uses no distribution. The raw tape bound below applies
even to decoded candidates that lose the comparison.
-/

namespace CVPRelease.SVPBoost

open Spec (Basis Coeff Shortest svpBits answer)
open LinftySVP.Algorithm (bits Memory)
open CVPBase.Distance (squared)
open RationalChart

variable {m n : ℕ} (Q : Basis m n) (pos : 0 < n) (tie : Tie n)

theorem select_nil : select Q pos tie [] = fallback Q pos tie := rfl

theorem no_candidates (xs : Tape n) (bad : ∀ z, some z ∈ xs → z = 0) :
    select Q pos tie xs = fallback Q pos tie := by
  have h := select_spec Q pos tie xs
  exact h.source.resolve_right (fun mem => h.ne (bad _ mem))

theorem select_norm (xs : Tape n) (j : Fin n) :
    ‖CVP.FixedMoves.point Q (select Q pos tie xs)‖ ≤
      ‖CVP.FixedMoves.point Q (Pi.single j 1)‖ := by
  rw [← ShortBits.residual_at_origin, ← ShortBits.residual_at_origin]
  exact ShortBits.residual_le_of_squared Q (select_column Q pos tie xs j)

/-- The no-longer-than-column guarantee is sufficient for the sharp width
estimate, even if the true shortest vector never occurs on this tape. -/
theorem select_field (hQ : LinearIndependent ℚ Q.col) (xs : Tape n) (j : Fin n) :
    2 * bits (select Q pos tie xs j) + 2 ≤ (svpBits Q).length := by
  have hn := (select_norm Q pos tie xs j).trans (ShortBits.column_norm_budget Q j)
  rw [Nat.add_comm m] at hn
  have h := ShortBits.point_size_le_column Q hQ j hn
  have hs := Nat.mul_le_mul_right n (ShortBits.rank_le_rows Q hQ)
  have hm : m ≤ m * n := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left m j.pos
  rw [ShortBits.basisExponent] at h
  change 2 * (select Q pos tie xs j).natAbs.size + 2 ≤ _
  rw [ShortBits.svp_length_eq]
  omega

/-- Output contract shared by abstract tapes and physical callers. -/
structure Safe (Q : Basis m n) (pos : 0 < n) (z : Coeff n) : Prop where
  ne : z ≠ 0
  point_ne : Exact.point Q z ≠ 0
  first : squared Q 0 z ≤ squared Q 0 (Pi.single (⟨0, pos⟩ : Fin n) 1)
  fields : ∀ j, 2 * bits (z j) + 2 ≤ (svpBits Q).length
  magnitude : ∀ j, (z j).natAbs < 2 ^ ((svpBits Q).length / 2)
  rankLength : (answer z).length ≤ n * (svpBits Q).length + 1
  cap : (answer z).length ≤ ShortBits.cap (svpBits Q).length
  words : (∑ j, (2 * bits (z j) + 2)) + 1 ≤ (svpBits Q).length ^ 2

theorem select_safe (hQ : LinearIndependent ℚ Q.col) (xs : Tape n) :
    Safe Q pos (select Q pos tie xs) := by
  have nz := (select_spec Q pos tie xs).ne
  have field := select_field Q pos tie hQ xs
  have rank := ShortBits.answer_length_of_fields (z := select Q pos tie xs) field
  have cap := rank.trans (ShortBits.rank_length_le_cap (ShortBits.rank_cost Q hQ))
  refine ⟨nz, ?_, select_column Q pos tie xs _, field, ?_, rank, cap, ?_⟩
  · rw [Projector.point_eq_latticeMap]
    exact (map_ne_zero_iff _ (CVPBase.latticeMap_injective_iff.mpr hQ)).mpr nz
  · intro j
    have h : 2 * (select Q pos tie xs j).natAbs.size + 2 ≤ (svpBits Q).length := field j
    exact Nat.size_le.mp (by omega)
  · rw [Wire.answer_length, ShortBits.cap_eq] at cap
    exact cap

/-- Either the fallback is kept or the winner occurs in the input. The
latter disjunct identifies a full accepted raw record, even on guest failure. -/
theorem raw_source (gs : List Memory) :
    let C := ShortBits.cap (svpBits Q).length
    let z := select Q pos tie (gs.map (Decode.reply n C))
    z = fallback Q pos tie ∨
      ∃ g ∈ gs, Decode.Accepts n C g ∧ Decode.reply n C g = some z ∧
        (∑ j, (2 * bits (z j) + 2)) + 1 ≤ C := by
  intro C z
  rcases (select_spec Q pos tie (gs.map (Decode.reply n C))).source with h | h
  · exact Or.inl h
  obtain ⟨g, hg, e⟩ := List.mem_map.mp h
  refine Or.inr ⟨g, hg, ?_, e, Decode.reply_widths pos e⟩
  by_contra bad
  rw [(Decode.reply_none_iff pos).mpr bad] at e
  contradiction

include pos in
theorem raw_rejected {C : ℕ} {g : Memory} (bad : ¬ Decode.Accepts n C g) (z : Coeff n) :
    update Q tie z (Decode.reply n C g) = z := by
  rw [(Decode.reply_none_iff pos).mpr bad, update_none]

/-- Continue the scan from the exact incumbent at a prefix cut. -/
theorem select_append (xs ys : Tape n) :
    select Q pos tie (xs ++ ys) = scan Q tie (select Q pos tie xs) ys :=
  List.foldl_append

#print axioms select_nil
#print axioms no_candidates
#print axioms select_norm
#print axioms select_append
#print axioms select_field
#print axioms select_safe
#print axioms raw_source
#print axioms raw_rejected

end CVPRelease.SVPBoost
