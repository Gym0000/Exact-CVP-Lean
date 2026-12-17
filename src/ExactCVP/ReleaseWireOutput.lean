import ExactCVP.ReleaseWireInteger

/-!
# Successful answers and stored replies

The leading status bit distinguishes the empty tuple from a failure.
All statements concern the actual public buffer predicate on one memory.
-/

namespace CVPRelease.Wire

open Spec LinftySVP.Algorithm

variable {n r : ℕ} {u : Memory} {z w : Coeff n}

theorem answer_injective : Function.Injective (answer (n := n)) :=
  fun _ _ h => List.ofFn_injective (encode_injective (List.cons.inj h).2)

/-- The integer list length recovers the rank even across different reply types. -/
theorem answer_dimension {v : Coeff r} (h : answer z = answer v) : n = r := by
  have fields := encode_injective (List.cons.inj h).2
  simpa only [List.length_ofFn] using congrArg List.length fields

theorem answer_ne_failure (z : Coeff n) : answer z ≠ [false] := by
  intro h
  cases h

/-- The successful rank-zero reply consists of just the success bit. -/
theorem answer_zero (v : Coeff 0) : answer v = [true] := by
  rw [answer, List.ofFn_zero]
  rfl

theorem stores_unique {xs ys : List Bool} (hx : Stores u xs) (hy : Stores u ys) : xs = ys :=
  hx.2.symm.trans hy.2

/-- The public tagged buffer realizes every bit string, including all the false bits. -/
theorem stores_loadBits (xs : List Bool) : Stores (loadBits xs) xs := by
  constructor
  · rw [WellFormedBuffer, loadBits_header, Int.toNat_natCast]
    refine ⟨Int.natCast_nonneg _, fun i => ?_⟩
    rw [loadBits_bit]
    split <;> simp
  · rw [readBits, loadBits_header, Int.toNat_natCast]
    refine Eq.trans ?_ (List.ofFn_get xs)
    apply congrArg List.ofFn
    funext i
    rw [loadBits_bit, List.get_eq_getElem]
    cases xs[i] <;> decide

/-- Loading the bits into the public memory representation preserves equality tests. -/
theorem loadBits_injective : Function.Injective loadBits := by
  intro xs ys h
  exact stores_unique (stores_loadBits xs) (h.symm ▸ stores_loadBits ys)

/-- The coefficient tuple in a fixed successful output state is unique. -/
theorem stores_answer_unique (hz : Stores u (answer z)) (hw : Stores u (answer w)) :
    z = w :=
  answer_injective (stores_unique hz hw)

theorem stores_answer_not_failure (hz : Stores u (answer z)) : ¬ Stores u [false] :=
  fun hf => answer_ne_failure z (stores_unique hz hf)

/-- Once a memory stores failure, it cannot store a successful tuple of any rank. -/
theorem stores_failure_no_success (hf : Stores u [false]) (n : ℕ) :
    ¬ ∃ v : Coeff n, Stores u (answer v) := by
  rintro ⟨v, hv⟩
  exact stores_answer_not_failure hv hf

/-- A successful state determines the rank as well as the coefficients. -/
theorem stores_answer_recover {v : Coeff r}
    (hz : Stores u (answer z)) (hv : Stores u (answer v)) : n = r ∧ HEq z v := by
  obtain rfl := answer_dimension (stores_unique hz hv)
  obtain rfl := stores_answer_unique hz hv
  exact ⟨rfl, HEq.rfl⟩

/-- A valid CVP reply has exactly one of the two interpretations. -/
theorem cvpOutput_cases (h : CVPOutput n u) :
    (Stores u [false] ∧ ∀ v : Coeff n, ¬ Stores u (answer v)) ∨
    (¬ Stores u [false] ∧ ∃! v : Coeff n, Stores u (answer v)) := by
  rcases h with hf | ⟨v, hv⟩
  · exact Or.inl ⟨hf, fun _ hw => stores_answer_not_failure hw hf⟩
  · exact Or.inr ⟨stores_answer_not_failure hv, v, hv, fun _ hw => stores_answer_unique hw hv⟩

/-- Validity together with exclusion of failure suffices for unique success. -/
theorem cvpOutput_unique (h : CVPOutput n u) (ok : ¬ Stores u [false]) :
    ∃! v : Coeff n, Stores u (answer v) :=
  ((cvpOutput_cases h).resolve_left fun hf => ok hf.1).2

/-- At rank zero the only valid replies are the two distinct one-bit buffers. -/
theorem cvpOutput_zero : CVPOutput 0 u ↔ Stores u [false] ∨ Stores u [true] := by
  constructor
  · rintro (hf | ⟨z, hz⟩)
    · exact Or.inl hf
    · exact Or.inr (answer_zero z ▸ hz)
  · rintro (hf | hs)
    · exact Or.inl hf
    · exact Or.inr ⟨0, by rw [answer_zero]; exact hs⟩

end CVPRelease.Wire
