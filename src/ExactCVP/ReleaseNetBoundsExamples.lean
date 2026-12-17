import ExactCVP.ReleaseNetBoundsBoundary

/-!
# Boundary witnesses on real tapes and guest executions

The literal writer is the supplied RAM test guest. Its clock can be chosen
to complete the writes. The examples do not assume an SVP certificate.
-/

namespace CVPRelease.NetBounds

open Spec CVP.Parameters CVPBase.Encoding
open LinftySVP.Algorithm (Program execute)
open Decode.Boundary (guest tagged writer_trial stored)

variable {m n : ℕ}

/-- Every fitting spelling can actually occur, including redundant digits
and either sign for zero. Use a constant observation bound for this guest. -/
theorem service_witness (A : Basis m n) (hn : 0 < n) {z : Coeff n} (fs : List Signed)
    (fit : (true :: pack fs).length ≤ ShortBits.cap (svpBits A).length)
    (words : fs.map Signed.integer = List.ofFn z) :
    ∃ T : Cost, z ∈ (NetCall.service (guest (tagged (true :: pack fs))) T A).support := by
  let ws := tagged (true :: pack fs)
  obtain ⟨t, _, writes⟩ := writer_trial (svpBits A) ws
  obtain ⟨s, hs⟩ := (execute (guest ws) (svpBits A) (t+1)).support_nonempty
  have yes : Decode.reply n (ShortBits.cap (svpBits A).length) s.mem = some z :=
    (Decode.reply_some_iff hn).mpr ⟨fs, stored (writes s hs), fit, words⟩
  refine ⟨fun _ _ => t, (PMF.mem_support_map_iff ..).mpr ⟨some z, ?_, rfl⟩⟩
  exact (PMF.mem_support_map_iff ..).mpr ⟨s, hs, yes⟩

private theorem false_word (k : ℕ) : Weights.Pure.word (fun _ : Fin k => false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

private theorem false_prefix (k b : ℕ) :
    Residue.prefixBits k (fun _ : Fin b => false) = fun _ => false := by
  funext i
  unfold Residue.prefixBits
  split <;> rfl

private theorem false_residue (n p H : ℕ) :
    Residue.paddedDraw n p H 1 (fun _ => false) = 0 := by
  rw [Residue.paddedDraw, false_prefix, Residue.draw_eq, Residue.accepted,
    Weights.Pure.firstAccepted]
  split
  · funext i
    change Residue.digit p (Weights.Pure.word (fun _ : Fin (Nat.clog 2 (Nat.pow p n)) =>
      false) / Nat.pow p i.val) = 0
    rw [false_word, Nat.zero_div, Residue.digit_zero]
  · rfl

/-- The lowest bins, offset zero, zero residue and negative sign. The
modulus is the composite 65536. This works even when both bins have width zero. -/
theorem identity_tape (A : Basis m n) (hn : 0 < n) (H : ℕ) :
    ∃ bits, NetTape.prepare A H bits = .ask ⟨A, 1, -1⟩ := by
  let b : NetTape.Bin H := ⟨0, Range.binCount_pos H⟩
  obtain ⟨bits, he⟩ := (NetTape.unpack_bijective n H).surjective
    (b, b, fun _ => false, fun _ => false, fun _ => true)
  have hb : b.val ≤ H := Nat.zero_le _
  have q : Range.candidate (b.val + 16) (NetTape.offset (b.val + 16)
      (fun _ : Fin (H + 16) => false)) = 65536 := by
    rw [NetTape.offset, false_prefix]
    change Nat.pow 2 (0 + 16) + Weights.Pure.word (fun _ : Fin (0 + 16) => false) = _
    rw [false_word]
  refine ⟨bits, ?_⟩
  rw [NetTape.prepare_blocks A _ he, NetTape.atBins, ite_eq_left ⟨hb, hb⟩]
  dsimp only [NetTape.forModulus]
  rw [q, false_residue, NetTape.request_zero A hn]
  rfl

/-- A deliberately wrong reply on an issued call. Its three digits are
010, its sign is negative, and its actual canonical re-encoding is shorter.
Gcd division and orientation give +1 before the signed multiplier gives -1. -/
theorem wrong_noncanonical (H : ℕ) :
    let A : Basis 1 1 := 1
    let c : NetTape.Call 1 1 := ⟨A, 1, -1⟩
    let z : Coeff 1 := fun _ => -2
    let fs : List Signed := [⟨[false, true, false], true⟩]
    ∃ bits T, NetTape.prepare A H bits = .ask c ∧
      z ∈ (NetCall.service (guest (tagged (true :: pack fs))) T c.query).support ∧
      ¬ Shortest c.query z ∧ (answer z).length < (true :: pack fs).length ∧
      c.decode z 0 = -1 ∧ DecodeBounds c z (svpBits A).length H := by
  intro A c z fs
  obtain ⟨bits, req⟩ := identity_tape A (by decide) H
  have fit : (true :: pack fs).length ≤ ShortBits.cap (svpBits A).length :=
    (show 9 ≤ ShortBits.cap 4 by decide).trans (ShortBits.cap_mono (wire_positive A))
  have words : fs.map Signed.integer = List.ofFn z := by
    rw [List.ofFn_succ, List.ofFn_zero]
    rfl
  obtain ⟨T, hz⟩ := service_witness A (by decide) fs fit words
  have hz' : z ∈ (NetCall.service (guest (tagged (true :: pack fs))) T c.query).support := hz
  refine ⟨bits, T, req, hz', ?_, ?_, ?_, (issued req hz').2⟩
  · intro h
    have cmp := h.2 (fun _ => 1) (by intro hh; simpa using congrFun hh 0)
    norm_num [CVPBase.Distance.squared, Fin.sum_univ_one, c, A, z] at cmp
  · rw [Wire.answer_length, Fin.sum_univ_one]
    decide
  · simp only [NetTape.Call.decode, Forced.scale, Forced.computeDecode, c,
      Forced.computeImage_eq, Matrix.one_mulVec]
    norm_num [Forced.computeCore, Forced.computeGcd, Forced.firstIndex, z, List.finRange_succ]

/-- A redundant all-zero magnitude with the negative sign reaches the
zero-gcd branch, and clipping at radius one retains its position. -/
theorem negative_zero (A : Basis m 1) :
    let fs : List Signed := [⟨[false], true⟩]
    ∃ T, (0 : Coeff 1) ∈ (NetCall.service (guest (tagged (true :: pack fs))) T A).support ∧
      Moves.keep A 0 [0] = [0] := by
  intro fs
  have fit : (true :: pack fs).length ≤ ShortBits.cap (svpBits A).length :=
    (show 5 ≤ ShortBits.cap 4 by decide).trans (ShortBits.cap_mono (wire_positive A))
  have words : fs.map Signed.integer = List.ofFn (0 : Coeff 1) := by
    rw [List.ofFn_succ, List.ofFn_zero]
    rfl
  obtain ⟨T, hz⟩ := service_witness A (by decide) fs fit words
  refine ⟨T, hz, ?_⟩
  rw [Moves.keep, List.map_cons, List.map_nil, Moves.clip_of_le A]
  simp [Rect.point_zero]

/-- Exact switch at the cap on an otherwise identical raw guest buffer. -/
theorem capacity_edge :
    let fs : List Signed := [⟨[false, true, false], true⟩]
    let g := LinftySVP.Algorithm.loadBits (true :: pack fs)
    Decode.reply 1 9 g = some (fun _ => -2) ∧ Decode.reply 1 8 g = none := by
  intro fs g
  constructor
  · apply (Decode.reply_some_iff (by decide)).mpr
    exact ⟨fs, Wire.stores_loadBits _, le_rfl, by rw [List.ofFn_succ, List.ofFn_zero]; rfl⟩
  · apply (Decode.reply_none_iff (by decide)).mpr
    rintro ⟨gs, hs, fit, _⟩
    have eq := (Wire.stores_length hs).symm.trans (Wire.stores_length
      (Wire.stores_loadBits (true :: pack fs)))
    have len : (true :: pack fs).length = 9 := rfl
    omega

/-- Radius one keeps both signs on the boundary and replaces the point
outside it in place. The input already contains a zero as well. -/
theorem clip_edge :
    let A : Basis 1 1 := 1
    let v : ℤ → Coeff 1 := fun a _ => a
    Moves.keep A 0 [v (-1), v 2, 0, v 1] = [v (-1), 0, 0, v 1] := by
  intro A v
  have test (a : ℤ) : Moves.inside A 0 (v a) = true ↔ (a : ℚ)^2 ≤ 1 := by
    rw [Moves.inside_iff_squared]
    simp [A, v, CVPBase.Distance.squared]
  have hz : (0 : Coeff 1) = v 0 := rfl
  simp only [hz, Moves.keep, List.map_cons, List.map_nil, Moves.clip, test]
  norm_num
  rfl

end CVPRelease.NetBounds
