import ExactCVP.ReleaseNetTapeProgram

/-!
# Pointwise behavior and legality

The saved multiplier, residue input and transmitted matrix can all be
recovered from the same tape. Query legality concerns every possible tape,
independently of the distribution used to answer a call.
-/

namespace CVPRelease.NetTape

open GDD.External GDD.External.SD16 CVP.FixedMoves

variable {m n H p : ℕ} (A : Spec.Basis m n) {x : Tape n H} {c : Call m n}
  {u v : Bin H} {t : Bits (H + 16)} {r : Bits (Residue.budget n H 1)} {s : Bits (H + 1)}

/-- All three prefixes used at a valid bin pair fit, even at the upper endpoints. -/
theorem widths_fit (hu : u.val ≤ H) (hv : v.val ≤ H) (t : Bits (H + 16)) (n : ℕ) :
    let i := u.val + 16
    let q := Range.candidate i (offset i t)
    i ≤ H + 16 ∧ Residue.bitCount n q 1 ≤ Residue.budget n H 1 ∧ v.val + 1 ≤ H + 1 :=
  ⟨Nat.add_le_add_right hu 16, Residue.candidate_bitCount_le n 1 hu _, Nat.succ_le_succ hv⟩

/-- A complete characterization of padding on a flat tape. -/
theorem prepare_padding_iff (hx : unpack n H x = (u, v, t, r, s)) :
    prepare A H x = .padding ↔ H < u.val ∨ H < v.val := by
  rw [prepare_blocks A x hx, atBins]
  split
  · rename_i h
    dsimp only [forModulus, request]
    split <;> simp [not_lt.mpr h.1, not_lt.mpr h.2]
  · rename_i h
    exact iff_of_true rfl (by omega)

/-- Characterize the other no-call path, including empty rank and nonunit pivots. -/
theorem prepare_rejected_iff (hx : unpack n H x = (u, v, t, r, s)) :
    let i := u.val + 16
    let q := Range.candidate i (offset i t)
    prepare A H x = .rejected ↔ (u.val ≤ H ∧ v.val ≤ H) ∧
      (n = 0 ∨ kernelChange (Residue.paddedDraw n q H 1 r) = none) := by
  intro i q
  let : NeZero q := ⟨(Mixture.candidate_pos i (offset i t)).ne'⟩
  rw [prepare_blocks A x hx, atBins]
  split
  · rename_i h
    rw [and_iff_right h]
    exact (request_rejected_iff A).trans (Rect.prepare_none_iff A (p := q))
  · rename_i h
    simp [h]

/-- The exact residue and signed word used by an issued call. -/
theorem prepare_ask_iff (hx : unpack n H x = (u, v, t, r, s)) :
    let i := u.val + 16
    let q := Range.candidate i (offset i t)
    prepare A H x = .ask c ↔ (u.val ≤ H ∧ v.val ≤ H) ∧
      Rect.prepare A (Residue.paddedDraw n q H 1 r) = some (c.change, c.query) ∧
      c.multiplier = Range.signedCandidate v.val (signed v.val s) := by
  intro i q
  rw [prepare_blocks A x hx, atBins]
  split
  · rename_i h
    rw [and_iff_right h]
    exact request_ask_iff A
  · rename_i h
    simp [h]

/-- At positive rank a zero residue issues the input basis itself. -/
theorem request_zero (hn : 0 < n) (p : ℕ) [NeZero p] (a : ℤ) :
    request A (0 : GFH.Residues n p) a = .ask ⟨A, 1, a⟩ := by
  apply (request_ask_iff A).mpr
  refine ⟨(Rect.prepare_some_iff A).mpr ⟨hn, kernelChange_zero, ?_⟩, rfl⟩
  simp [Rect.computeQuery_eq]

/-- Exhaustion is a zero residue, so the multiplier and the external reply
still matter. -/
theorem exhausted (hn : 0 < n) [NeZero p] (j : ℕ)
    (he : Residue.accepted n p 1 (Residue.prefixBits (Residue.bitCount n p 1) r) = none) :
    forModulus A H j p r s = .ask ⟨A, 1, Range.signedCandidate j (signed j s)⟩ := by
  rw [forModulus, Residue.paddedDraw, Residue.draw_eq, he]
  exact request_zero A hn p _

theorem nonunit_rejected [NeZero p] {z : GFH.Residues n p} {i : Fin n}
    (hi : firstNonzero z = some i) (hu : ¬ IsUnit (z i)) (a : ℤ) :
    request A z a = .rejected :=
  (request_rejected_iff A).mpr ((Rect.prepare_none_iff A).mpr
    (Or.inr (kernelChange_nonunit hi hu)))

/-- Even a caller that supplies arbitrary bits at rank zero cannot issue a query. -/
theorem rank_zero (B : Spec.Basis m 0) (H : ℕ) (bits : Tape 0 H) :
    (prepare B H bits).query? = none := by
  dsimp only [prepare, atBins]
  split <;> rfl

/-- Suffix changes in any of the three reserved blocks leave the whole plan
unchanged. The residue cutoff depends on the selected offset. -/
theorem unused_bits {t' : Bits (H + 16)} {r' : Bits (Residue.budget n H 1)}
    {s' : Bits (H + 1)}
    (ht : Residue.prefixBits (u.val + 16) t = Residue.prefixBits (u.val + 16) t')
    (hr : let i := u.val + 16
          let q := Range.candidate i (offset i t)
          Residue.prefixBits (Residue.bitCount n q 1) r =
            Residue.prefixBits (Residue.bitCount n q 1) r')
    (hs : Residue.prefixBits (v.val + 1) s = Residue.prefixBits (v.val + 1) s') :
    atBins A H u v t r s = atBins A H u v t' r' s' := by
  unfold atBins
  split
  · rename_i h
    have ho : offset (u.val + 16) t = offset (u.val + 16) t' := congrArg word ht
    have hw : signed v.val s = signed v.val s' := by
      rw [Residue.prefixBits_eq (Nat.succ_le_succ h.2),
        Residue.prefixBits_eq (Nat.succ_le_succ h.2)] at hs
      unfold signed offset
      rw [Residue.prefixBits_eq h.2, Residue.prefixBits_eq h.2]
      exact Prod.ext (congrFun hs Weights.Pure.first)
        (congrArg word (funext fun i => congrFun hs i.succ))
    dsimp only [forModulus, Residue.paddedDraw]
    dsimp only at hr
    rw [← ho, hw, hr]
  · rfl

theorem multiplier_bounds (j : ℕ) (w : Bool × Fin (Nat.pow 2 j)) :
    2 ^ j ≤ (Range.signedCandidate j w).natAbs ∧
      (Range.signedCandidate j w).natAbs < 2 ^ (j + 1) := by
  have he : (Range.signedCandidate j w).natAbs = Range.candidate j w.2 := by
    unfold Range.signedCandidate
    split <;> simp
  rw [he, pow_succ']
  exact Finset.mem_Ico.mp (Range.candidate_mem _ _)

/-- Remove the tape from the premises of downstream query results. -/
theorem prepare_witness (h : prepare A H x = .ask c) :
    ∃ q : ℕ, 0 < q ∧ q.size ≤ H + 17 ∧
      ∃ z : GFH.Residues n q, Rect.prepare A z = some (c.change, c.query) ∧
        0 < c.multiplier.natAbs ∧ c.multiplier.natAbs < 2 ^ (H + 1) := by
  rcases hparts : unpack n H x with ⟨u, v, t, r, s⟩
  obtain ⟨hv, hc, hm⟩ := (prepare_ask_iff A hparts).mp h
  let i := u.val + 16
  let a := offset i t
  refine ⟨Range.candidate i a, Mixture.candidate_pos i a,
    Rect.candidate_width (Nat.add_le_add_right hv.1 16) a, _, hc, ?_⟩
  rw [hm]
  have bound := multiplier_bounds v.val (signed v.val s)
  exact ⟨(Nat.two_pow_pos _).trans_le bound.1,
    bound.2.trans_le (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hv.2))⟩

/-- The change is nonsingular and hence preserves rank even on a dependent input. -/
theorem prepare_rank (h : prepare A H x = .ask c) :
    c.change.det ≠ 0 ∧ c.query = A * (Int.castRingHom ℚ).mapMatrix c.change ∧
      c.query.rank = A.rank := by
  obtain ⟨q, hq, _, z, hz, _⟩ := prepare_witness A h
  let : NeZero q := ⟨hq.ne'⟩
  obtain ⟨_, hD, hQ⟩ := (Rect.prepare_some_iff A).mp hz
  have hd := kernelChange_det_ne_zero hD
  rw [Rect.computeQuery_eq] at hQ
  refine ⟨hd, hQ, ?_⟩
  rw [hQ]
  apply Matrix.rank_mul_eq_left_of_det_ne_zero
  rw [← RingHom.map_det]
  change (c.change.det : ℚ) ≠ 0
  exact_mod_cast hd

/-- Every transmitted basis has positive full column rank and bounded wire length.
The saved matrix identifies the shortest-reply event for the original coordinates. -/
theorem prepare_legal (hA : LinearIndependent ℚ A.col) (h : prepare A H x = .ask c) :
    0 < n ∧ LinearIndependent ℚ c.query.col ∧ c.query.rank = n ∧
      (Spec.svpBits c.query).length ≤ 8 * ((Spec.svpBits A).length + H + 1) ^ 2 ∧
      Mixture.shortestReplies (point A) c.change = {v | Spec.Shortest c.query v} := by
  obtain ⟨q, hq, hw, z, hz, _⟩ := prepare_witness A h
  let : NeZero q := ⟨hq.ne'⟩
  obtain ⟨hn, _, _, hQ, _⟩ := Rect.prepare_legal A hA hz
  refine ⟨hn, hQ, ?_, Rect.prepare_length A hw hz, Rect.shortestReplies_eq A hA hz⟩
  rw [Matrix.rank_eq_finrank_span_cols]
  exact (linearIndependent_iff_card_eq_finrank_span.mp hQ).symm.trans (Fintype.card_fin _)

/-- Legality stated directly on the pure query projection. -/
theorem query_legal (hA : LinearIndependent ℚ A.col) {Q : Spec.Basis m n}
    (h : (prepare A H x).query? = some Q) :
    0 < n ∧ LinearIndependent ℚ Q.col ∧ Q.rank = n := by
  cases hp : prepare A H x with
  | padding | rejected => simp [hp, Plan.query?] at h
  | ask call =>
    have he : call.query = Q := Option.some.inj (hp ▸ h : (Plan.ask call).query? = some Q)
    obtain ⟨hn, hQ, hr, _⟩ := prepare_legal A hA hp
    exact he ▸ And.intro hn (And.intro hQ hr)

end CVPRelease.NetTape
