import ExactCVP.ReleaseSuffixTable
import ExactCVP.ReleaseLeafTV

/-!
# Laws of the finite bit tape and the unshifted Gaussian table

Both laws are pushforwards. In particular a repeated payload gets the sum
of the probabilities of its indices. Exhaustion is a separate event on the
input tape, even if a successful draw can also return the fallback payload.
-/

noncomputable section

namespace CVPRelease.Suffix

open Finset GDD.Prob
open scoped Real

variable {α P : Type*} {N : ℕ}

section Finite

variable [Fintype α]

/-- Normalize a finite family of masses before applying a decoder. -/
def finitePMF (w : α → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : 0 < ∑ i, w i) : PMF α :=
  pmfOfReal (fun i => w i / ∑ j, w j) (fun i => div_nonneg (hw i) hs.le)
    (by simpa only [← sum_div, div_self hs.ne'] using
      hasSum_fintype (fun i => w i / ∑ j, w j))

theorem finitePMF_mass (w : α → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : 0 < ∑ i, w i) (i : α) :
    (finitePMF w hw hs i).toReal = w i / ∑ j, w j := by
  rw [finitePMF, pmfOfReal_apply_toReal]

theorem finitePMF_event (w : α → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : 0 < ∑ i, w i)
    (f : α → P) (E : Set P) :
    eventProb ((finitePMF w hw hs).map f) E =
      (∑ i, w i * Weights.hit E (f i)) / ∑ j, w j := by
  rw [eventProb_map, eventProb_eq_tsum_weighted, tsum_fintype, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [finitePMF_mass, div_mul_eq_mul_div]
  by_cases hi : f i ∈ E <;> simp [Weights.hit, hi]

/-- Counting probability on a finite nonempty type. -/
def uniform (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  finitePMF (fun _ => 1) (fun _ => zero_le_one)
    (sum_pos (fun _ _ => zero_lt_one) univ_nonempty)

theorem uniform_mass [Nonempty α] (x : α) :
    (uniform α x).toReal = 1 / Fintype.card α := by
  rw [uniform, finitePMF_mass]
  simp

theorem uniform_event [Nonempty α] (X : α → P) (E : Set P) :
    eventProb ((uniform α).map X) E = Weights.prob X E := by
  rw [uniform, finitePMF_event]
  simp [Weights.prob, Weights.mean]

end Finite

section Tape

variable (t : Table N) (fallback : Fin N) (f : Fin N → P) (r : ℕ)

/-- All complete strings, including when there is just the empty string. -/
def fairTape : PMF (Tape t r) := uniform _

theorem fairTape_mass (bits : Tape t r) :
    (fairTape t r bits).toReal = 1 / 2 ^ tapeBits t r := by
  rw [fairTape, uniform_mass, tape_card, Nat.cast_pow, Nat.cast_ofNat]

/-- The actual output distribution, with no conditioning on success. -/
def actual : PMF P := (fairTape t r).map (draw t fallback f)

theorem actual_event (E : Set P) :
    eventProb (actual t fallback f r) E =
      Weights.prob (fun x : Tape t r => draw t fallback f x) E :=
  uniform_event _ _

/-- Exhaustion is measured on the original flat bit string. -/
def fallbackProb : ℝ := eventProb (fairTape t r) {bits | attempt t bits = none}

theorem fallbackProb_eq (ht : 0 < total t) :
    fallbackProb t r = Weights.reject (total t) ^ r := by
  have he : fallbackProb t r =
      eventProb ((uniform (Tape t r)).map (attempt t)) {none} := by
    rw [eventProb_map]
    rfl
  rw [he, uniform_event, Weights.prob]
  simp only [attempt, Weights.Pure.firstAccepted_eq]
  rw [Weights.mean_blocks (fun x : Weights.Tape (total t) r =>
    Weights.hit {none} (Weights.firstAccepted (total t) x))]
  exact Weights.exhaustion_prob ht r

theorem fallbackProb_le (ht : 0 < total t) : fallbackProb t r ≤ 1 / 2 ^ r := by
  rw [fallbackProb_eq t r ht, ← one_div_pow]
  exact Weights.reject_pow_le ht r

/-- Exact probability of each event, including every tape that exhausts
its attempts and every successful ticket in the preimage of the event. -/
theorem actual_mixture (ht : 0 < total t) (E : Set P) :
    eventProb (actual t fallback f r) E =
      (1 - fallbackProb t r) * Weights.law (fun i => lookup t i) f E +
        fallbackProb t r * Weights.hit E (f fallback) := by
  rw [actual_event, fallbackProb_eq t r ht]
  exact Weights.Pure.drawBits_law (A := lookup t) ht fallback r f E

/-- Count the strings giving a specified event. This uses an integer
numerator even when success and fallback have the same payload. -/
theorem actual_count (E : Set P) [DecidablePred (· ∈ E)] :
    eventProb (actual t fallback f r) E =
      (#{x : Tape t r | draw t fallback f x ∈ E} : ℝ) / 2 ^ tapeBits t r := by
  rw [actual_event, Weights.prob_eq_card, tape_card, Nat.cast_pow, Nat.cast_ofNat]

theorem actual_error (ht : 0 < total t) (E : Set P) :
    |eventProb (actual t fallback f r) E - Weights.law (fun i => lookup t i) f E| ≤
      fallbackProb t r := by
  have hpos : 0 < ∑ i, (lookup t i : ℝ) := by
    rw [total_eq_sum] at ht
    exact_mod_cast ht
  have h := Weights.law_mem (fun i => Nat.cast_nonneg (lookup t i)) hpos f E
  have hdiff : |Weights.hit E (f fallback) - Weights.law (fun i => lookup t i) f E| ≤ 1 := by
    have hy := Weights.hit_mem E (f fallback)
    rw [abs_le]
    constructor <;> linarith only [h.1, h.2, hy.1, hy.2]
  have hp : 0 ≤ fallbackProb t r := eventProb_nonneg _ _
  rw [actual_mixture t fallback f r ht,
    show ∀ a b c : ℝ, (1 - a) * b + a * c - b = a * (c - b) from
      fun a b c => by ring, abs_mul, abs_of_nonneg hp]
  exact mul_le_of_le_one_right hp hdiff

end Tape

section Target

/-- The original score in the exponent, without a minimum shift. -/
def weight (q u : ℚ) : ℝ := Real.exp (-π * (u : ℝ) / (q : ℝ))

theorem weight_pos (q u : ℚ) : 0 < weight q u := Real.exp_pos _

variable (v : Fin N → ℚ) (hN : 0 < N) (q : ℚ) (f : Fin N → P)

theorem weight_sum_pos (h : 0 < N) : 0 < ∑ i, weight q (v i) :=
  sum_pos (fun i _ => weight_pos q (v i)) ⟨⟨0, h⟩, mem_univ _⟩

/-- Normalize on indices and then apply the payload map. -/
def target : PMF P :=
  (finitePMF (fun i => weight q (v i)) (fun i => (weight_pos q (v i)).le)
    (weight_sum_pos v q hN)).map f

theorem target_event (E : Set P) :
    eventProb (target v hN q f) E = Weights.law (fun i => weight q (v i)) f E :=
  finitePMF_event _ _ _ _ _

/-- Each index contributes its own mass, including all repetitions. -/
theorem target_atom (y : P) [DecidableEq P] :
    (target v hN q f y).toReal =
      (∑ i with f i = y, weight q (v i)) / ∑ i, weight q (v i) := by
  rw [← eventProb_singleton, target_event, Weights.law_eq_sum]
  rfl

theorem target_shifted (E : Set P) :
    eventProb (target v hN q f) E =
      Weights.law (Weights.shiftedGaussian hN (π / (q : ℝ)) (fun i => (v i : ℝ))) f E := by
  rw [target_event, Weights.shiftedGaussian_law]
  have he : (fun i => weight q (v i)) =
      Weights.gaussian (π / (q : ℝ)) (fun i => (v i : ℝ)) := by
    funext i
    unfold weight Weights.gaussian
    congr 1
    ring
  rw [he]

end Target

end CVPRelease.Suffix
