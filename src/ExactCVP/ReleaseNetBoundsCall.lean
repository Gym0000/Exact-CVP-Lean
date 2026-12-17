import ExactCVP.ReleaseNetTape
import ExactCVP.ReleaseDecode
import ExactCVP.ReleaseNetCall
import ExactCVP.ReleaseShortBits
import ExactCVP.ReleaseWeakStable

/-!
# Widths at the optional call boundary

The length parameter can be the SVP wire length or any upper bound on it.
The height parameter can also be rounded up. All estimates are deterministic
or hold on the full support of the indicated kernel, at any observation time.
-/

namespace CVPRelease.NetBounds

open Spec CVP.Parameters
open LinftySVP.Algorithm (Program Memory)

/-- Maximum length of the actual rational request, including its two dimensions. -/
def queryBits (L H : ℕ) : ℕ := 8 * Nat.pow (L + H + 1) 2

/-- Maximum length of an accepted reply, including the success marker. -/
def replyBits (L H : ℕ) : ℕ := 64 * Nat.pow (L + H + 1) 4

theorem queryBits_eq (L H : ℕ) : queryBits L H = 8 * (L + H + 1)^2 := rfl

theorem replyBits_eq (L H : ℕ) : replyBits L H = 64 * (L + H + 1)^4 := rfl

/-- A bound on all magnitude words, including zeros. -/
def Words {n : ℕ} (z : Coeff n) (w : ℕ) : Prop := ∀ i, (z i).natAbs.size ≤ w

/-- Both fields of a reduced rational, including its positive denominator. -/
def Fields (q : ℚ) (a b : ℕ) : Prop := q.num.natAbs.size ≤ a ∧ q.den.size ≤ b

variable {m n L H h w : ℕ} {A : Basis m n} {c : NetTape.Call m n}
  {bits : NetTape.Tape n h} {z : Coeff n}

theorem Words.zero (n w : ℕ) : Words (0 : Coeff n) w := fun _ => Nat.zero_le _

theorem Words.mono {v : ℕ} (hz : Words z w) (hw : w ≤ v) : Words z v :=
  fun i => (hz i).trans hw

theorem Words.wire (hz : Words z w) : (answer z).length ≤ n * (2*w + 2) + 1 :=
  ShortBits.answer_length_of_size hz

theorem words_of_wire (hw : (answer z).length ≤ w) : Words z (w / 2) := by
  intro i
  have hterm := Finset.single_le_sum (s := Finset.univ)
    (f := fun j => 2 * (z j).natAbs.size + 2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [Wire.answer_length] at hw
  omega

theorem wire_positive (A : Basis m n) : 4 ≤ (svpBits A).length := by
  rw [Wire.svpBits_length]
  omega

theorem cap_le_query (hw : w ≤ queryBits L H) : ShortBits.cap w ≤ replyBits L H := by
  refine (ShortBits.cap_mono hw).trans_eq ?_
  rw [ShortBits.cap_eq, queryBits_eq, replyBits_eq]
  ring

/-- Saved operands and the exact wire sent to the guest. -/
structure RequestBounds (c : NetTape.Call m n) (L H : ℕ) : Prop where
  rank : 0 < n
  rankBits : n.size ≤ L
  change : ∀ i j, (c.change i j).natAbs.size ≤ H + 17
  query : ∀ i j, Fields (c.query i j) (1 + L + (H + 17)) (1 + L)
  multiplier : c.multiplier.natAbs.size ≤ H + 1
  wire : (svpBits c.query).length ≤ queryBits L H

/-- A bound for every issued call. The witness modulus need only be positive. -/
theorem prepare_le (req : NetTape.prepare A h bits = .ask c)
    (hl : (svpBits A).length ≤ L) (hh : h ≤ H) : RequestBounds c L H := by
  obtain ⟨p, hp, hw, r, hr, _, ha⟩ := NetTape.prepare_witness A req
  let : NeZero p := ⟨hp.ne'⟩
  obtain ⟨hn, hd, hq⟩ := (Rect.prepare_some_iff A).mp hr
  have hw' := hw.trans (Nat.add_le_add_right hh 17)
  have hsize : n.size ≤ (svpBits A).length := by rw [Wire.svpBits_length]; omega
  refine ⟨hn, hsize.trans hl, fun i j => (Nat.size_le_size (Rect.change_bound hd i j)).trans hw',
    ?_, (Nat.size_le.mpr ha).trans (Nat.succ_le_succ hh), ?_⟩
  · intro i j
    rw [hq]
    have he := Rect.query_entry_width A hd i j
    exact ⟨he.1.trans (Nat.add_le_add (Nat.add_le_add_left hl 1) hw'),
      he.2.trans (Nat.add_le_add_left hl 1)⟩
  · refine (Rect.prepare_length A hw' hr).trans ?_
    rw [queryBits_eq]
    gcongr

theorem prepare (req : NetTape.prepare A h bits = .ask c) :
    RequestBounds c (svpBits A).length h :=
  prepare_le req le_rfl le_rfl

theorem RequestBounds.cap (hc : RequestBounds c L H) :
    ShortBits.cap (svpBits c.query).length ≤ replyBits L H :=
  cap_le_query hc.wire

variable {S : Program} {T : Cost} {x : List Bool} {t : ℕ}
  {g : Memory} {o : Option (Coeff n)}

/-- A raw memory accepted by the real parser. The original possibly redundant
spelling and the canonical re-encoding both fit the same cap. -/
theorem accepted (hc : RequestBounds c L H)
    (yes : Decode.reply n (ShortBits.cap (svpBits c.query).length) g = some z) :
    (∃ fs : List CVPBase.Encoding.Signed,
      Stores g (true :: CVPBase.Encoding.pack fs) ∧
      (true :: CVPBase.Encoding.pack fs).length ≤ replyBits L H ∧
      fs.map CVPBase.Encoding.Signed.integer = List.ofFn z) ∧
    (answer z).length ≤ replyBits L H ∧ Words z (replyBits L H / 2) := by
  obtain ⟨fs, hs, hf, he⟩ := (Decode.reply_some_iff hc.rank).mp yes
  have hw := (Decode.reply_length hc.rank yes).trans hc.cap
  exact ⟨⟨fs, hs, hf.trans hc.cap, he⟩, hw, words_of_wire hw⟩

/-- No assumption on the guest execution, syntax or expected rank. At rank
zero the coordinate bound is vacuous, including for an empty input wire. -/
theorem kernel_words (ho : o ∈ (Decode.kernel S x t n).support) :
    Words (NetCall.unpack o) (ShortBits.cap x.length / 2) := by
  cases o with
  | none => exact Words.zero _ _
  | some v =>
    intro i
    have hn := Nat.zero_lt_of_lt i.isLt
    have hw : (answer v).length ≤ ShortBits.cap x.length := by
      rw [Wire.answer_length, ShortBits.cap_eq]
      exact Decode.kernel_widths hn ho
    exact words_of_wire hw i

/-- The local cap alone bounds every unpacked word, even for a query
that was not generated by the movement sampler. -/
theorem service_words (hz : z ∈ (NetCall.service S T A).support) :
    Words z ((svpBits A).length^2 / 2) := by
  obtain ⟨_, ho, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
  rw [← ShortBits.cap_eq]
  exact kernel_words ho

/-- The accepted vector has a *total* canonical wire budget. Rejection
has no vector payload. -/
theorem kernel_reply (hc : RequestBounds c L H)
    (ho : o ∈ (Decode.kernel S (svpBits c.query) t n).support) :
    (o = none ∨ ∃ v, o = some v ∧ (answer v).length ≤ replyBits L H) ∧
      Words (NetCall.unpack o) (replyBits L H / 2) := by
  refine ⟨?_, (kernel_words ho).mono (Nat.div_le_div_right hc.cap)⟩
  cases o with
  | none => exact Or.inl rfl
  | some v =>
    obtain ⟨_, _, yes⟩ := (PMF.mem_support_map_iff ..).mp ho
    exact Or.inr ⟨v, rfl, (Decode.reply_length hc.rank yes).trans hc.cap⟩

/-- Even if the observation clock is arbitrary, the only additional vector
introduced by the service is the all-zero fallback. -/
theorem service_reply (hc : RequestBounds c L H)
    (hz : z ∈ (NetCall.service S T c.query).support) :
    (z = 0 ∨ (answer z).length ≤ replyBits L H) ∧ Words z (replyBits L H / 2) := by
  obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
  obtain ⟨cases, hw⟩ := kernel_reply hc ho
  refine ⟨?_, hw⟩
  rcases cases with rfl | ⟨v, rfl, hv⟩
  · exact Or.inl rfl
  · exact Or.inr hv

/-- If the fallback is materialized as a fresh canonical answer, charge its
signs and delimiters too. This works even for matrices with no rows. -/
theorem service_wire (hc : RequestBounds c L H)
    (hz : z ∈ (NetCall.service S T c.query).support) :
    (answer z).length ≤ max (2*n + 1) (replyBits L H) := by
  rcases (service_reply hc hz).1 with rfl | hwire
  · apply le_max_of_le_left
    simp [Wire.answer_length, Nat.mul_comm]
  · exact le_max_of_le_right hwire

/-- With at least one row the transmitted matrix already pays for the
zero tuple's delimiters. The grid also pays for them with zero rows. -/
theorem service_wire_of_rows (hm : 0 < m) (hc : RequestBounds c L H)
    (hz : z ∈ (NetCall.service S T c.query).support) :
    (answer z).length ≤ replyBits L H := by
  refine (service_wire hc hz).trans (max_le ?_ le_rfl)
  have hn : n ≤ m * n := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right n hm
  have hw := Rect.entry_count_le c.query
  have hp := wire_positive c.query
  have hlen : 2*n + 1 ≤ (svpBits c.query).length := by omega
  exact hlen.trans ((Nat.le_mul_of_pos_right _ (by omega)).trans hc.cap)

end CVPRelease.NetBounds
