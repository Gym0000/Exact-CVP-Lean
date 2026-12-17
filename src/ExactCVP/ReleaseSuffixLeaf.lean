import ExactCVP.ReleaseSuffixTV

/-!
# Identifying the reference PMF with the retained suffix law

Only the retained weights are required to have the specified form. Their
common positive multiplier cancels in normalization. No assumption about
the omitted mass enters the proof of the first-stage bound.
-/

noncomputable section

namespace CVPRelease.Suffix

open Finset GDD.Prob

variable {P Z : Type*} {N a : ℕ} {S : Finset P} {f : Fin N → P}

/-- A table with neither duplicates nor missing or extraneous entries. -/
structure Enumerates (f : Fin N → P) (S : Finset P) : Prop where
  injective : Function.Injective f
  mem_iff : ∀ y, y ∈ S ↔ ∃ i, f i = y

theorem Enumerates.of_equiv (e : Fin N ≃ ↥S) : Enumerates (fun i => (e i).val) S where
  injective := fun _ _ h => e.injective (Subtype.ext h)
  mem_iff y := by
    constructor
    · intro hy
      obtain ⟨i, hi⟩ := e.surjective ⟨y, hy⟩
      exact ⟨i, congrArg Subtype.val hi⟩
    · rintro ⟨i, rfl⟩
      exact (e i).property

theorem Enumerates.of_image [DecidableEq P] (hinj : Function.Injective f)
    (h : univ.image f = S) : Enumerates f S := by
  refine ⟨hinj, fun y => ?_⟩
  rw [← h]
  simp

theorem Enumerates.mem (he : Enumerates f S) (i : Fin N) : f i ∈ S :=
  (he.mem_iff _).mpr ⟨i, rfl⟩

theorem Enumerates.sum_eq (he : Enumerates f S) (g : P → ℝ) :
    (∑ i, g (f i)) = ∑ y ∈ S, g y := by
  refine sum_bij (fun i _ => f i) (fun i _ => he.mem i)
    (fun _ _ _ _ h => he.injective h) ?_ (fun _ _ => rfl)
  intro y hy
  obtain ⟨i, hi⟩ := (he.mem_iff y).mp hy
  exact ⟨i, mem_univ _, hi⟩

theorem Enumerates.card (he : Enumerates f S) : S.card = N := by
  classical
  have h : univ.image f = S := by
    ext y
    simp [he.mem_iff]
  rw [← h, card_image_of_injective _ he.injective, card_univ, Fintype.card_fin]

/-- Finite expansion of the retained PMF through any bijective listing. -/
theorem table_event (W : LeafTV.Weights P) (he : Enumerates f S)
    (hS : 0 < ∑ y ∈ S, W.w y) (E : Set P) :
    eventProb (W.table S hS).pmf E = Weights.law (fun i => W.w (f i)) f E := by
  rw [eventProb_eq_tsum_weighted, tsum_eq_sum (s := S)]
  · rw [← he.sum_eq, Weights.law, Weights.weighted, sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [W.table_mass, Set.indicator_of_mem (he.mem i), ← he.sum_eq W.w, div_mul_eq_mul_div]
    rfl
  · intro y hy
    rw [W.table_mass, Set.indicator_of_notMem hy, zero_div, zero_mul]

section Scaled

variable {W : LeafTV.Weights P} {v : Fin N → ℚ} {q : ℚ} {c : ℝ}
  (hN : 0 < N) (he : Enumerates f S) (hc : 0 < c)
  (hw : ∀ i, W.w (f i) = c * weight q (v i))

include he hc hw

/-- Positivity of the retained real mass follows from the enumeration
and the score formula alone. -/
theorem table_pos (hn : 0 < N) : 0 < ∑ y ∈ S, W.w y := by
  rw [← he.sum_eq]
  exact sum_pos (fun i _ => (hw i).symm ▸ mul_pos hc (weight_pos q (v i)))
    ⟨⟨0, hn⟩, mem_univ _⟩

/-- The unshifted payload law is precisely the normalized restriction.
This equality works with any proof of positivity of the retained mass. -/
theorem target_eq_table (hS : 0 < ∑ y ∈ S, W.w y) :
    target v hN q f = (W.table S hS).pmf := by
  apply PMF.ext
  intro y
  apply (ENNReal.toReal_eq_toReal_iff' ((target v hN q f).apply_ne_top y)
    ((W.table S hS).pmf.apply_ne_top y)).mp
  rw [← eventProb_singleton, ← eventProb_singleton, target_event, table_event W he hS]
  unfold Weights.law Weights.weighted
  simp only [hw, mul_assoc, ← mul_sum]
  exact (mul_div_mul_left _ _ hc.ne').symm

variable (hq : 0 < q)

include hq

/-- The missing first-stage TV inequality, for arbitrary precision, attempt
count and choice of fallback. The decoder is the actual listing of S. -/
theorem tvDist_table_le (hS : 0 < ∑ y ∈ S, W.w y) (b r : ℕ) (fallback : Fin N) :
    tvDist (actual (build v hN q b) fallback f r) (W.table S hS).pmf ≤
      1 / 2 ^ r + 2 * N * (1 / 2 ^ b) := by
  rw [← target_eq_table hN he hc hw hS]
  exact tvDist_actual_le v hN q hq b r fallback f

theorem tvDist_table_budget (hS : 0 < ∑ y ∈ S, W.w y) (ha : N ≤ 2 ^ a)
    (p : ℕ) (fallback : Fin N) :
    tvDist (actual (build v hN q (a + p + 3)) fallback f (p + 2))
      (W.table S hS).pmf ≤ 1 / 2 ^ p :=
  (tvDist_table_le hN he hc hw hq hS _ _ fallback).trans (budget ha p)

variable {R : LeafTV.ReverseLaw P Z} {K : P → PMF Z} {τ η : ℝ}

/-- The tail and conditional kernel bounds remain independent of ticket
sampling. Neither positivity nor first-stage accuracy is an input here. -/
theorem tableGuarantee (ha : N ≤ 2 ^ a) (p : ℕ) (fallback : Fin N)
    (htail : W.omitted S ≤ τ)
    (hsecond : ∀ y ∈ S, tvDist (K y) (R.draw y) ≤ η) :
    LeafTV.TableGuarantee W R S
      (actual (build v hN q (a + p + 3)) fallback f (p + 2)) K τ (1 / 2 ^ p) η :=
  LeafTV.TableGuarantee.of_mem (table_pos he hc hw hN) htail
    (tvDist_table_budget hN he hc hw hq _ ha p fallback) hsecond

/-- No reverse approximation is needed when using the given reverse law. -/
theorem tableGuarantee_exact (R : LeafTV.ReverseLaw P Z) (ha : N ≤ 2 ^ a)
    (p : ℕ) (fallback : Fin N) :
    LeafTV.TableGuarantee W R S
      (actual (build v hN q (a + p + 3)) fallback f (p + 2)) R.draw
      (W.omitted S) (1 / 2 ^ p) 0 :=
  tableGuarantee hN he hc hw hq ha p fallback le_rfl (fun _ _ => (tvDist_self _).le)

end Scaled

end CVPRelease.Suffix
