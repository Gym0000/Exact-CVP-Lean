import ExactCVP.ReleaseIntegerReversePath
import ExactCVP.ReleaseIntegerReverseSupport

/-!
# Operand bounds for the entire window at each reachable center

The tape width depends only on the squared widths and precision. The
arithmetic can use a separate bound on the centers actually encountered.
The series estimate includes the unreduced products with the Machin
fraction, all Taylor updates and the rounding division.
-/

namespace CVPRelease.IntegerReverse

open GDD.Sampling
open Scalar (Tape)
open ScalarBounds (ratBits signedBits CandidateBounds coinBits exponentNum exponentDen)
open Series (precision terms piRatio)
open AtanProof (registerBudget)

variable {d w p u : ℕ} {q : Fin d → ℚ} {c : Fin d → State d → ℚ}

/-- Common magnitude width for the scaled inputs, the exponential
accumulator and all its rounding intermediates. -/
def seriesWidth (w p : ℕ) : ℕ :=
  Nat.pow (5 * w + 2 * p + 6 + registerBudget (precision (coinBits p)) + terms (coinBits p) + 2) 2

theorem seriesWidth_le (w : ℕ) (hp : 1 ≤ p) :
    seriesWidth w p ≤ (5 * w + 2 * p + 6 + 4096 * (6 * p + 82) ^ 2 + 10 * (3 * p + 38) + 2) ^ 2 := by
  have hh := ScalarBounds.scalarBudgetCoinBits_le hp
  rw [ScalarBounds.scalarBudgetCoinBits_eq] at hh
  have hj : precision (coinBits p) + 2 ≤ 6 * p + 82 := by unfold precision; omega
  have ht : terms (coinBits p) ≤ 10 * (3 * p + 38) := by unfold terms; omega
  have hb : registerBudget (precision (coinBits p)) ≤ 4096 * (6 * p + 82) ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hj _)
  exact Nat.pow_le_pow_left (by omega) _

/-- Register and ticket guarantees for a candidate, even if the integer
cutoff would skip evaluation of the series on this input. -/
structure CoinBounds (q a : ℚ) (w p : ℕ) (k : ℤ) : Prop extends CandidateBounds q a w p k where
  nonneg : 0 ≤ exponentNum q a k
  ticket_le : IntegerSampler.ticket q a (coinBits p) k ≤ 2 ^ coinBits p
  ticket_bits : (IntegerSampler.ticket q a (coinBits p) k).size ≤ 3 * p + 38
  expansion :
    let h := coinBits p
    let t := piRatio (precision h)
    Expansion.ExpansionSpec (seriesWidth w p) (exponentNum q a k * t.1)
      (exponentDen q a * t.2) (terms h) h

theorem coin_bounds {q a : ℚ} {k : ℤ} (hq : 0 < q) (hp : 1 ≤ p)
    (h : CandidateBounds q a w p k) : CoinBounds q a w p k := by
  have hx := ScalarBounds.exponentNum_nonneg q a k
  have hr := (IntegerSampler.ticket_spec hq a (coinBits p) k).1
  refine ⟨h, hx, hr, ?_, ?_⟩
  · have hh := ScalarBounds.scalarBudgetCoinBits_le hp
    rw [ScalarBounds.scalarBudgetCoinBits_eq] at hh
    exact (Nat.size_le_size hr).trans (Nat.size_pow.trans_le (by omega))
  · let j := precision (coinBits p)
    have ht := AtanProof.piRatio_spec j
    have hn := ht.num_bits
    have hd := ht.den_bits
    rw [AtanProof.signedBits_eq] at hn hd
    have hn' : (piRatio j).1.natAbs.size ≤ registerBudget j := Nat.le_of_succ_le hn
    have hd' : (piRatio j).2.natAbs.size ≤ registerBudget j := Nat.le_of_succ_le hd
    exact Expansion.terms_spec (mul_nonneg hx ht.num_pos.le) (mul_pos h.exponent.pos ht.den_pos)
      (Expansion.mul_bits h.exponent.num hn')
      (Expansion.mul_bits (h.exponent.den.trans (by omega : 3 * w ≤ 5 * w + 2 * p + 6)) hd')
      (coinBits p)

/-- Includes both endpoints, the modal fallback and every valid index. -/
structure WindowBounds (q a : ℚ) (w p : ℕ) : Prop extends ScalarBounds.ShiftedBounds q a w p where
  series : ∀ k ∈ scalarWindow (.shifted a) (scalarCeilWidth q) (scalarBudgetT (1 / 2 ^ p)),
    CoinBounds q a w p k

theorem reachable_bounds (hq : ∀ i, 0 < q i) (hw : ∀ i, ratBits (q i) ≤ w)
    (hp : 1 ≤ p) (hc : CenterWidth p q c u) {i : Fin d} {v : State d}
    (hr : Reachable p q c i v) : WindowBounds (q i) (c i v) (max w u) p := by
  have hs := ScalarBounds.shifted_bounds (hq i) ((hw i).trans (le_max_left w u))
    ((hc i v hr).trans (le_max_right w u)) hp
  exact ⟨hs, fun k hk => coin_bounds (hq i) hp (hs.candidate k hk)⟩

/-- A supported coordinate has an active coin, even if that particular
execution obtained it by exhaustion. The rest of the window is certified too. -/
theorem support_bounds (hq : ∀ i, 0 < q i) (hw : ∀ i, ratBits (q i) ≤ w)
    (hp : 1 ≤ p) (hc : CenterWidth p q c u) {z : State d}
    (hz : z ∈ (reversePMF 0 d (kernel p q c)).support) (i : Fin d) :
    let a := c i (before i z)
    WindowBounds (q i) a (max w u) p ∧ CoinBounds (q i) a (max w u) p (z i) ∧
      exponentNum (q i) a (z i) < (coinBits p : ℤ) * exponentDen (q i) a := by
  have hr : Reachable p q c i (before i z) := (PMF.mem_support_map_iff ..).mpr ⟨z, hz, rfl⟩
  have hb := reachable_bounds hq hw hp hc hr
  obtain ⟨hm, ht⟩ := (supported_iff hq p c z).mp hz i
  exact ⟨hb, hb.series _ hm, lt_of_not_ge fun h => ht.ne' (ticket_cutoff _ _ _ _ h)⟩

theorem resources_at (hq : ∀ i, 0 < q i) (hw : ∀ i, ratBits (q i) ≤ w)
    (hp : 1 ≤ p) (hc : CenterWidth p q c u) (x : Tape (tapeBits d w p)) (i : Fin d) :
    let z := program w p q c x
    WindowBounds (q i) (c i (before i z)) (max w u) p :=
  reachable_bounds hq hw hp hc ((reachable_iff hq hw hp c i _).mpr ⟨x, rfl⟩)

theorem program_bounds (hq : ∀ i, 0 < q i) (hw : ∀ i, ratBits (q i) ≤ w)
    (hp : 1 ≤ p) (hc : CenterWidth p q c u) (x : Tape (tapeBits d w p)) (i : Fin d) :
    let z := program w p q c x
    CoinBounds (q i) (c i (before i z)) (max w u) p (z i) :=
  (resources_at hq hw hp hc x i).series _ (program_path hq hw hp c x i).window

theorem signedBits_le (hq : ∀ i, 0 < q i) (hw : ∀ i, ratBits (q i) ≤ w)
    (hp : 1 ≤ p) (hc : CenterWidth p q c w) (x : Tape (tapeBits d w p)) (i : Fin d) :
    signedBits (program w p q c x i) ≤ w + p + 5 := by
  simpa only [max_self] using (program_bounds hq hw hp hc x i).signed

/-- A reverse induction rule for establishing the reachable-center hypothesis.
It suffices to control a center on suffixes of integers of the indicated length. -/
theorem centerWidth_of_bounded_suffix (hq : ∀ i, 0 < q i) (hw : ∀ i, ratBits (q i) ≤ w)
    (hp : 1 ≤ p) (hc : ∀ i z, (∀ j, i < j → signedBits (z j) ≤ max w u + p + 5) →
      ratBits (c i (before i z)) ≤ u) : CenterWidth p q c u := by
  apply centerWidth_iff.mpr
  intro i z
  induction i using WellFoundedGT.induction with
  | ind i ih =>
    intro hs
    apply hc i z
    intro j hij
    have hj := ih j hij (fun l hjl => hs l (hij.trans hjl))
    have hm := ((kernel_support hq p c j _ _).mp (hs j hij)).1
    exact (ScalarBounds.candidate_bounds (hq j) ((hw j).trans (le_max_left w u))
      (hj.trans (le_max_right w u)) hp hm).signed

/-- Finite tapes always give some finite uniform center width. This existence
result does not claim polynomial growth of an arbitrary center function. -/
theorem exists_centerWidth (hq : ∀ i, 0 < q i) (hw : ∀ i, ratBits (q i) ≤ w)
    (hp : 1 ≤ p) (c : Fin d → State d → ℚ) : ∃ u, CenterWidth p q c u := by
  let size (x : Tape (tapeBits d w p)) (i : Fin d) := ratBits (c i (before i (program w p q c x)))
  let B (x : Tape (tapeBits d w p)) := Finset.univ.sup (size x)
  refine ⟨Finset.univ.sup B, (centerWidth_tape_iff hq hw hp).mpr fun x i => ?_⟩
  have h : B x ≤ Finset.univ.sup B := Finset.le_sup (f := B) (Finset.mem_univ _)
  exact le_trans (Finset.le_sup (f := size x) (Finset.mem_univ i)) h

#print axioms CoinBounds
#print axioms coin_bounds
#print axioms WindowBounds
#print axioms reachable_bounds
#print axioms centerWidth_of_bounded_suffix
#print axioms exists_centerWidth

end CVPRelease.IntegerReverse
