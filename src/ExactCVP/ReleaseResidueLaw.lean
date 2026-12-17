import ExactCVP.ReleaseResidueDigits

/-! # Exact distribution from a finite string of fair bits

Uniform averaging on the entire bit string gives a single exhaustion
probability. Every successful vector has the same unconditional mass.
The formulas below also account for the extra mass at the zero fallback.
-/

namespace CVPRelease.Residue

open GDD.External GDD.Prob

variable {n p r : ℕ}

/-- Factorization of arbitrary tests of the individual flat input bits. -/
theorem fair_bits (n p r : ℕ) (g : Fin (bitCount n p r) → Bool → ℝ) :
    Weights.mean (fun bits : Fin (bitCount n p r) → Bool => ∏ i, g i (bits i)) =
      ∏ i, (g i false + g i true) / 2 := by
  rw [Weights.mean_prod_fin g]
  simp [Weights.mean, add_comm]

/-- Exhaustion means that every whole word was out of range. -/
theorem accepted_none_iff (bits : Fin (bitCount n p r) → Bool) :
    accepted n p r bits = none ↔
      ∀ i : Fin r, p ^ n ≤ Weights.Pure.word
        (Weights.blocks (k := Nat.clog 2 (p ^ n)) bits i) := by
  rw [accepted, Option.map_eq_none_iff, Weights.Pure.firstAccepted_eq,
    Weights.firstAccepted_none_iff]
  simp only [Weights.Pure.word_eq]
  rfl

/-- The accepted vector encodes precisely the first in-range word. -/
theorem accepted_some_iff [NeZero p] (bits : Fin (bitCount n p r) → Bool)
    (z : GFH.Residues n p) :
    accepted n p r bits = some z ↔
      let w := fun i : Fin r => Weights.Pure.word
        (Weights.blocks (k := Nat.clog 2 (p ^ n)) bits i)
      ∃ i, w i = encode z ∧ ∀ j, j < i → p ^ n ≤ w j := by
  let t : Fin (p ^ n) := ⟨encode z, encode_lt z⟩
  have ht : digits n p t = z := digits_encode z
  have hmap (o : Option (Fin (p ^ n))) : o.map (digits n p) = some z ↔ o = some t := by
    rw [← ht]
    cases o with
    | none => simp
    | some x => simp [(digits_bijective n p).injective.eq_iff]
  rw [accepted, Weights.Pure.firstAccepted_eq, hmap, Weights.firstAccepted_some_iff]
  simp only [Weights.Pure.word_eq]
  rfl

/-- Testing the outcome of rejection against an arbitrary real function
separates the successful uniform law and the exhausted strings. -/
theorem accepted_mean (n p r : ℕ) [NeZero p] (f : Option (GFH.Residues n p) → ℝ) :
    Weights.mean (fun bits => f (accepted n p r bits)) =
      (1 - Weights.reject (p ^ n) ^ r) * Weights.mean (fun z => f (some z)) +
        Weights.reject (p ^ n) ^ r * f none := by
  let g := fun o : Option (Fin (p ^ n)) => f (o.map (digits n p))
  have hm : 0 < p ^ n := pow_pos (NeZero.pos p) n
  simp only [accepted, Weights.Pure.firstAccepted_eq]
  change Weights.mean (fun bits : Weights.FlatTape (p ^ n) r =>
    g (Weights.firstAccepted (p ^ n) (r := r) (Weights.blocks bits))) = _
  rw [Weights.mean_blocks (fun x : Weights.Tape (p ^ n) r => g (Weights.firstAccepted _ x)),
    Weights.firstAccepted_mean hm r g]
  have hu := Weights.mean_equiv (Equiv.ofBijective _ (digits_bijective n p))
    (fun z => f (some z))
  exact congrArg (fun a => (1 - Weights.reject (p ^ n) ^ r) * a +
    Weights.reject (p ^ n) ^ r * f none) hu

theorem exhaustion_prob (n p r : ℕ) [NeZero p] :
    Weights.prob (accepted n p r) {none} = Weights.reject (p ^ n) ^ r := by
  rw [Weights.prob, accepted_mean]
  simp [Weights.hit, Weights.mean]

theorem exhaustion_bound (n p r : ℕ) [NeZero p] :
    Weights.prob (accepted n p r) {none} ≤ (1 / 2 : ℝ) ^ r := by
  rw [exhaustion_prob]
  exact Weights.reject_pow_le (pow_pos (NeZero.pos p) n) r

/-- The denominator counts vectors. The numerator is the probability that
at least one complete word passed the cutoff. -/
theorem accepted_prob [NeZero p] (r : ℕ) (z : GFH.Residues n p) :
    Weights.prob (accepted n p r) {some z} =
      (1 - Weights.reject (p ^ n) ^ r) / Fintype.card (GFH.Residues n p) := by
  classical
  rw [Weights.prob, accepted_mean]
  have h : (fun y => Weights.hit {some z} (some y)) =
      fun y => if y = z then 1 else 0 := by
    funext y
    by_cases hy : y = z <;> simp [Weights.hit, hy]
  rw [h]
  simp [Weights.mean, Weights.hit, div_eq_mul_inv]

/-- A dimension-independent relative guarantee, counting successful strings only. -/
theorem accepted_prob_ge [NeZero p] (r : ℕ) (z : GFH.Residues n p) :
    (1 - (1 / 2 : ℝ) ^ r) / Fintype.card (GFH.Residues n p) ≤
      Weights.prob (accepted n p r) {some z} := by
  rw [accepted_prob]
  exact div_le_div_of_nonneg_right
    (sub_le_sub_left (Weights.reject_pow_le (pow_pos (NeZero.pos p) n) r) 1)
    (Nat.cast_nonneg _)

/-- An integer form of the exact law. There are `2 ^ k - p ^ n` rejected
words per attempt. The remaining tapes split evenly among all vectors. -/
theorem accepted_count [NeZero p] (r : ℕ) (z : GFH.Residues n p) :
    (Finset.univ.filter fun bits => accepted n p r bits = some z).card * p ^ n +
      (2 ^ Nat.clog 2 (p ^ n) - p ^ n) ^ r = 2 ^ bitCount n p r := by
  let d := 2 ^ Nat.clog 2 (p ^ n)
  have hmd : p ^ n ≤ d := Nat.le_pow_clog (by decide) _
  have hm : (0 : ℝ) < ((p ^ n : ℕ) : ℝ) := by exact_mod_cast pow_pos (NeZero.pos p) n
  have hd : (0 : ℝ) < d := hm.trans_le (by exact_mod_cast hmd)
  have hb : 2 ^ bitCount n p r = d ^ r := by
    change (2 : ℕ) ^ (r * Nat.clog 2 (p ^ n)) = d ^ r
    rw [Nat.mul_comm, pow_mul]
  have hq : Weights.reject (p ^ n) = ((d - p ^ n : ℕ) : ℝ) / d := by
    rw [Nat.cast_sub hmd, sub_div, div_self hd.ne', Weights.reject]
    simp only [d, Nat.cast_pow, Nat.cast_ofNat]
  have h := accepted_prob r z
  rw [Weights.prob_eq_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    card_residues, hb, hq, Nat.cast_pow d, div_pow,
    div_eq_div_iff (pow_pos hd r).ne' hm.ne', sub_mul, one_mul,
    div_mul_cancel₀ _ (pow_pos hd r).ne'] at h
  rw [hb]
  exact_mod_cast eq_sub_iff_add_eq.mp h

/-- An exhausted string contributes the test value at the zero vector. -/
theorem draw_mean (n p r : ℕ) [NeZero p] (f : GFH.Residues n p → ℝ) :
    Weights.mean (fun bits => f (draw n p r bits)) =
      (1 - Weights.reject (p ^ n) ^ r) * Weights.mean f +
        Weights.reject (p ^ n) ^ r * f 0 := by
  simp only [draw_eq]
  exact accepted_mean n p r (fun o => f (o.getD 0))

/-- Counting strings and pushing forward the uniform PMF give the same law. -/
theorem uniform_map_prob {α β : Type} [Fintype α] [Nonempty α] (f : α → β) (E : Set β) :
    eventProb ((Mixture.uniform α).map f) E = Weights.prob f E := by
  rw [PMF.map, Mixture.uniform_bind_prob]
  apply congrArg (Weights.mean (α := α))
  funext x
  by_cases h : f x ∈ E <;> simp [Function.comp, eventProb, Weights.hit, h]

/-- PMF with exhaustion kept distinct from the accepted zero word. -/
noncomputable def acceptedLaw (n p r : ℕ) : PMF (Option (GFH.Residues n p)) :=
  (Mixture.uniform (Fin (bitCount n p r) → Bool)).map (accepted n p r)

theorem acceptedLaw_ge [NeZero p] (r : ℕ) (z : GFH.Residues n p) :
    (1 - (1 / 2 : ℝ) ^ r) / Fintype.card (GFH.Residues n p) ≤
      eventProb (acceptedLaw n p r) {some z} := by
  rw [acceptedLaw, uniform_map_prob]
  exact accepted_prob_ge r z

/-- The successful part of the PMF is a scalar multiple of the ideal law
on every set of vectors, including sets containing zero. -/
theorem acceptedLaw_prob [NeZero p] (r : ℕ) (E : Set (GFH.Residues n p)) :
    eventProb (acceptedLaw n p r) (some '' E) =
      (1 - Weights.reject (p ^ n) ^ r) * eventProb ((Mixture.exactDraws n).residues p) E := by
  have hu : eventProb ((Mixture.exactDraws n).residues p) E = Weights.mean (Weights.hit E) := by
    have h := uniform_map_prob (id : GFH.Residues n p → GFH.Residues n p) E
    rw [PMF.map_id] at h
    exact h
  have hs : (fun z => Weights.hit (some '' E) (some z)) = Weights.hit E := by
    funext z
    by_cases hz : z ∈ E <;> simp [Weights.hit, hz]
  have hn : Weights.hit (some '' E) none = 0 := by simp [Weights.hit]
  rw [acceptedLaw, uniform_map_prob, Weights.prob, accepted_mean, hu, hs, hn, mul_zero, add_zero]

/-- For a nonempty attempt sequence the acceptance probability is positive
and division by it gives exactly the uniform probability of the event. -/
theorem conditional_uniform [NeZero p] (hr : 0 < r) (E : Set (GFH.Residues n p)) :
    0 < eventProb (acceptedLaw n p r) {none}ᶜ ∧
    eventProb (acceptedLaw n p r) (some '' E) / eventProb (acceptedLaw n p r) {none}ᶜ =
      eventProb ((Mixture.exactDraws n).residues p) E := by
  have hn : eventProb (acceptedLaw n p r) {none} = Weights.reject (p ^ n) ^ r := by
    rw [acceptedLaw, uniform_map_prob, exhaustion_prob]
  have hq := Weights.reject_pow_le (pow_pos (NeZero.pos p) n) r
  have hpos := sub_pos.mpr (hq.trans_lt (pow_lt_one₀ (by norm_num) (by norm_num) hr.ne'))
  rw [eventProb_compl, hn, acceptedLaw_prob]
  exact ⟨hpos, mul_div_cancel_left₀ _ hpos.ne'⟩

/-- PMF used in the direction trial. Its only random input is the flat tape. -/
noncomputable def residues (n p r : ℕ) : PMF (GFH.Residues n p) :=
  (Mixture.uniform (Fin (bitCount n p r) → Bool)).map (draw n p r)

/-- Exact mixture after any continuation, even one of infinite support. -/
theorem residues_bind_prob {β : Type} [NeZero p] (r : ℕ)
    (F : GFH.Residues n p → PMF β) (E : Set β) :
    eventProb ((residues n p r).bind F) E =
      (1 - Weights.reject (p ^ n) ^ r) *
        eventProb (((Mixture.exactDraws n).residues p).bind F) E +
      Weights.reject (p ^ n) ^ r * eventProb (F 0) E := by
  change eventProb ((residues n p r).bind F) E =
    (1 - Weights.reject (p ^ n) ^ r) *
      eventProb ((Mixture.uniform (GFH.Residues n p)).bind F) E +
    Weights.reject (p ^ n) ^ r * eventProb (F 0) E
  rw [residues, PMF.bind_map, Mixture.uniform_bind_prob, Mixture.uniform_bind_prob]
  exact draw_mean n p r (fun z => eventProb (F z) E)

/-- Replacing the uniform draw loses at most one factor, independently of
the continuation and of the event. -/
theorem residues_bind_ge {β : Type} [NeZero p] (r : ℕ)
    (F : GFH.Residues n p → PMF β) (E : Set β) :
    (1 - (1 / 2 : ℝ) ^ r) * eventProb (((Mixture.exactDraws n).residues p).bind F) E ≤
      eventProb ((residues n p r).bind F) E := by
  have hm := pow_pos (NeZero.pos p) n
  rw [residues_bind_prob]
  exact le_add_of_le_of_nonneg
    (mul_le_mul_of_nonneg_right (sub_le_sub_left (Weights.reject_pow_le hm r) 1)
      (eventProb_nonneg _ _))
    (mul_nonneg (pow_nonneg (Weights.reject_mem hm).1 r) (eventProb_nonneg _ _))

theorem residues_ge [NeZero p] (r : ℕ) (E : Set (GFH.Residues n p)) :
    (1 - (1 / 2 : ℝ) ^ r) * eventProb ((Mixture.exactDraws n).residues p) E ≤
      eventProb (residues n p r) E := by
  simpa only [PMF.bind_pure] using residues_bind_ge r PMF.pure E

/-- The zero atom receives precisely the extra exhaustion mass. -/
theorem residues_atom [NeZero p] (r : ℕ) (z : GFH.Residues n p) :
    eventProb (residues n p r) {z} =
      (1 - Weights.reject (p ^ n) ^ r) / (p : ℝ) ^ n +
        (if z = 0 then Weights.reject (p ^ n) ^ r else 0) := by
  have h := residues_bind_prob r PMF.pure {z}
  rw [PMF.bind_pure, PMF.bind_pure, Mixture.residue_prob, ← div_eq_mul_one_div,
    eventProb_singleton (PMF.pure _)] at h
  by_cases hz : z = 0 <;> simpa [hz] using h

end CVPRelease.Residue
