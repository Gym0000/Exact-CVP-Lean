import ExactCVP.ReleaseNetBoundsGrid

/-!
# Empty inputs and optional calls

The tagged matrix wire has a header even for a 0 by 0 matrix. An empty
guest input is nevertheless meaningful for the total mathematical kernel.
These two conventions are distinguished below.
-/

namespace CVPRelease.NetBounds

open Spec CVP.Parameters GDD.Prob
open LinftySVP.Algorithm (Program Memory)

variable {m n t d k u H : ℕ} {S : Program} {T : Cost} {x : List Bool}
  {o : Option (Coeff n)}

theorem no_empty_wire (A : Basis m n) : (svpBits A).length ≠ 0 :=
  (show 0 < (svpBits A).length from lt_of_lt_of_le (by decide) (wire_positive A)).ne'

/-- At capacity zero the scan is empty. It passes the count test precisely
at expected rank zero, where the only vector is the empty function. -/
theorem reply_zero_cap (g : Memory) (n : ℕ) :
    Decode.reply n 0 g = if n = 0 then some 0 else none := by
  have no : ¬ Decode.marked 0 g = true := by
    intro yes
    obtain ⟨ys, _, le⟩ := Decode.marked_iff.mp yes
    simp at le
  have fr : Parse.Framing (Decode.stream 0 g) [] [] :=
    ⟨by rw [Decode.stream, ite_eq_right no]; rfl, Or.inl rfl⟩
  rw [Decode.reply_framed n fr]
  cases n with
  | zero =>
    exact congrArg some (Subsingleton.elim _ _)
  | succ n => simp

theorem kernel_zero_length (S : Program) (t n : ℕ) (hx : x.length = 0) :
    Decode.kernel S x t n = PMF.pure (if n = 0 then some 0 else none) := by
  rw [Decode.kernel, hx, show ShortBits.cap 0 = 0 by rfl]
  simp only [reply_zero_cap]
  exact PMF.map_const ..

/-- Either degenerate input gives zero after the actual unpack operation.
For positive input length no condition on the syntax is needed at rank zero. -/
theorem unpack_fallback (ho : o ∈ (Decode.kernel S x t n).support)
    (h : x.length = 0 ∨ n = 0) : NetCall.unpack o = 0 := by
  rcases h with hx | rfl
  · rw [kernel_zero_length S t n hx, PMF.mem_support_pure_iff] at ho
    rw [ho]
    split <;> rfl
  · exact Subsingleton.elim ..

/-- Padding, nonunit pivots and absent answers leave no unbounded data
in the returned coefficient vector. -/
theorem local_failure (p : NetTape.Plan m n) (h : p.query? = none)
    (r : Option (Coeff n)) : p.finish r = 0 := by
  cases p with
  | padding | rejected => rfl
  | ask c => cases h

theorem rejected_guest (c : NetTape.Call m n) {g : Memory} {C : ℕ}
    (bad : Decode.reply n C g = none) : c.decode (NetCall.unpack (Decode.reply n C g)) = 0 := by
  rw [bad]
  exact NetTape.decode_zero c

/-- No invocation at rank zero. The tape still contains its reserved
offset and signed blocks, and the zero tuple costs its single marker. -/
theorem rank_zero (A : Basis m 0) (u : ℕ) (bits : NetTape.Tape 0 (Weak.height A u))
    (K : NetTape.Service m 0) :
    Weak.height A u = 0 ∧ Moves.height A u = 0 ∧
    NetTape.length 0 (Weak.height A u) = 17 ∧
    (NetTape.prepare A (Weak.height A u) bits).query? = none ∧
    NetTape.draw A K (Weak.height A u) = PMF.pure 0 ∧
    (answer (0 : Coeff 0)).length = 1 := by
  have h : Weak.height A u = 0 := Nat.zero_mul _
  exact ⟨h, (Moves.height_eq A u).trans h, by rw [h, NetTape.length_zero],
    NetTape.rank_zero A _ bits, NetTape.draw_zero_rank A K _, rfl⟩

private theorem iid_zero (r : ℕ) :
    iidList (PMF.pure (0 : Coeff 0)) r = PMF.pure (List.replicate r 0) := by
  induction r with
  | zero => exact iidList_zero _
  | succ r ih => rw [iidList_succ, PMF.pure_bind, ih, PMF.pure_map, List.replicate_succ]

/-- The empty-rank sample has the ordinary scheduled length, with no
special convention dropping positions from the list. -/
theorem sample_rank_zero (A : Basis m 0) (K : NetTape.Service m 0) (u d k : ℕ) :
    RobustNet.sample A K u d k =
      PMF.pure (List.replicate (Moves.repetitions 0 d k) 0) := by
  have h : Weak.height A u = 0 := Nat.zero_mul _
  rw [RobustNet.sample, RobustNet.stream, h, NetTape.draw_zero_rank, iid_zero, PMF.pure_map,
    Moves.keep, List.map_replicate, show Moves.clip A u 0 = 0 from Subsingleton.elim ..]

/-- In particular no capacity is needed for digits of the fallback, even
when the header alone describes a very large rank. -/
theorem service_payload {L : ℕ} {c : NetTape.Call m n} {z : Coeff n}
    (hc : RequestBounds c L H) (hz : z ∈ (NetCall.service S T c.query).support) :
    (∑ j, (z j).natAbs.size) ≤ replyBits L H / 2 := by
  rcases (service_reply hc hz).1 with rfl | hw
  · simp
  · rw [Wire.answer_length, Finset.sum_add_distrib, ← Finset.mul_sum] at hw
    omega

end CVPRelease.NetBounds
