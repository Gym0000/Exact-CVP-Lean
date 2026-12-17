import ExactCVP.ReleaseDenseCoeffLaw

/-!
# Supported replies and the missing answer

A nonempty group always returns a coefficient when the second list is
nonempty. This includes the internal fallback after all block replies
abort. A timeout and an empty traversal have different record laws,
although both give the caller a missing coefficient.
-/

namespace CVPRelease.DenseCoeff

open Spec Twice TileRows Truncate
open CVP.Parameters (Schedule)
open CVP.Recombination (Draw)

variable {m n k : ℕ} {c : Schedule} {B : Basis m n} {t t₁ t₂ : Fin m → ℚ}
    {h d : Coeff n} {xs ys : List (Coeff n)} {raw : List (Pair n)}
    {Z₀ : LinftySVP.Algorithm.Program} {T : ℕ → ℕ}

theorem chosen_nil_iff : chosen raw = [] ↔ raw = [] := by
  constructor
  · intro nil
    cases raw with
    | nil => rfl
    | cons p ps =>
      have mem : label p.1 p.2 ∈ chosen (p :: ps) :=
        mem_chosen.mpr ⟨p.1, p.2, List.mem_cons_self, rfl⟩
      rw [nil] at mem
      contradiction
  · rintro rfl
    rfl

/-- A key emitted by the join has both a midpoint and a difference.
The remaining empty-side check is exactly emptiness of the second list. -/
theorem keyLaw_none_iff {r : Option (Coeff n)} (hd : d ∈ chosen raw)
    (hr : r ∈ (keyLaw B t t₁ t₂ h ys Z₀ T raw d).support) : r = none ↔ ys = [] := by
  obtain ⟨a, b, pair, lab⟩ := mem_chosen.mp hd
  have mem : (a,b) ∈ selectPairs raw d := mem_selectPairs.mpr ⟨pair, lab⟩
  let C := prepare B t t₁ t₂
  have hu := keepRows_pos (C.midRow h) mem
  have hv := keepRows_pos C.diffRow mem
  unfold keyLaw pairsLaw runPairsWith at hr
  dsimp only at hr
  rw [dite_eq_left hu, dite_eq_left hv] at hr
  split at hr
  · rename_i pos
    obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
    simp [List.ne_nil_of_length_pos pos]
  · rename_i empty
    have nil : ys = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos empty)
    exact ⟨fun _ => nil, fun _ => (PMF.mem_support_pure_iff ..).mp hr⟩

/-- No correctness premise is needed to classify a missing coefficient
on a retained draw. -/
theorem visits_none_iff {φ : Draw k n} {rs : List (Option (Coeff n))}
    (hr : rs ∈ (visits B t t₁ t₂ h xs ys Z₀ T φ).support) :
    choose B t rs = none ↔ hashPairs φ xs = [] ∨ ys = [] := by
  have rel := (visits_support ..).mp hr
  have noKeys : hashPairs φ xs = [] ↔ rs = [] := by
    rw [← chosen_nil_iff, ← List.length_eq_zero_iff, rel.length_eq, List.length_eq_zero_iff]
  have each (r) (mem : r ∈ rs) : r = none ↔ ys = [] := by
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp mem
    have hi : i.val < (chosen (hashPairs φ xs)).length := by rw [rel.length_eq]; exact i.isLt
    exact keyLaw_none_iff (List.get_mem _ ⟨i.val, hi⟩) (rel.get hi i.isLt)
  rw [noKeys]
  rcases choose_spec B t rs with ⟨eq, all⟩ | ⟨z, eq, mem, _⟩
  · refine ⟨fun _ => ?_, fun _ => eq⟩
    cases rs with
    | nil => exact .inl rfl
    | cons r tail => exact .inr ((each r List.mem_cons_self).mp (all r List.mem_cons_self))
  · rw [eq]
    constructor
    · intro bad
      cases bad
    · rintro (rfl | nil)
      · contradiction
      · exact (each _ mem).mpr nil

/-- All possible causes of a missing final answer, including empty
accepted joins. Only the first disjunct is a timeout. -/
theorem law_none_iff :
    none ∈ (law c B t t₁ t₂ h xs ys Z₀ T).support ↔
      ∃ φ : Draw (Nat.log 2 xs.length) n, Meter.limit c n < charge c B t t₁ t₂ h xs ys φ ∨
        hashPairs φ xs = [] ∨ ys = [] := by
  rw [law_eq, records, PMF.mem_support_map_iff, Meter.limit_eq]
  constructor
  · rintro ⟨_ | ⟨φ, rs⟩, hr, he⟩
    · obtain ⟨φ, excess⟩ := (timeout_iff ..).mp hr
      exact ⟨φ, .inl excess⟩
    · obtain ⟨_, mem⟩ := (mem_cut_iff ..).mp hr
      exact ⟨φ, .inr ((visits_none_iff mem).mp he)⟩
  · rintro ⟨φ, fail⟩
    rcases le_or_gt (charge c B t t₁ t₂ h xs ys φ) (16 * denseBudget c 2 n) with keep | excess
    · obtain ⟨rs, mem⟩ := (visits B t t₁ t₂ h xs ys Z₀ T φ).support_nonempty
      exact ⟨some (φ, rs), (mem_cut_iff ..).mpr ⟨keep, mem⟩,
        (visits_none_iff mem).mpr (fail.resolve_left (not_lt.mpr keep))⟩
    · exact ⟨none, (timeout_iff ..).mpr ⟨φ, excess⟩, rfl⟩

/-- Every supported coefficient comes from a retained draw and an
ordered list of supported replies. The converse keeps every error path. -/
theorem law_some_iff (z : Coeff n) :
    some z ∈ (law c B t t₁ t₂ h xs ys Z₀ T).support ↔
      ∃ φ : Draw (Nat.log 2 xs.length) n, hashGate c B t t₁ t₂ h xs ys φ = true ∧
        ∃ rs ∈ (visits B t t₁ t₂ h xs ys Z₀ T φ).support, choose B t rs = some z := by
  rw [law_eq]
  simp only [gate_charge, Meter.limit_eq]
  exact mem_answer_iff (B := denseBudget c 2 n) (cost := charge c B t t₁ t₂ h xs ys)
    (visits B t t₁ t₂ h xs ys Z₀ T) (fun _ => choose B t) z

/-- The missing record has exactly the fraction of hash draws rejected
by the integer gate. This count does not depend on the signed replies. -/
theorem records_timeout_mass (c : Schedule) (B : Basis m n) (t t₁ t₂ : Fin m → ℚ)
    (h : Coeff n) (xs ys : List (Coeff n)) (Z₀ : LinftySVP.Algorithm.Program) (T : ℕ → ℕ) :
    (records c B t t₁ t₂ h xs ys Z₀ T none).toReal =
      ((Finset.univ.filter fun φ : Draw (Nat.log 2 xs.length) n =>
        hashGate c B t t₁ t₂ h xs ys φ = false).card : ℝ) /
        Fintype.card (Draw (Nat.log 2 xs.length) n) := by
  rw [records, timeout_mass]
  simp only [← Bool.not_eq_true, gate_charge, Meter.limit_eq, not_le]

#print axioms chosen_nil_iff
#print axioms keyLaw_none_iff
#print axioms visits_none_iff
#print axioms law_none_iff
#print axioms law_some_iff
#print axioms records_timeout_mass

end CVPRelease.DenseCoeff
