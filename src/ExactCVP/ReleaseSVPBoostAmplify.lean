import ExactCVP.ReleaseSVPBoostLaw

/-!
# Exact miss probability and amplification

A hit refers to the decoded reply itself. It is stronger than the assertion
that the winner is shortest. A shortest column can rescue a complete miss.
-/

noncomputable section
namespace CVPRelease.SVPBoost

open Spec (Basis Coeff Shortest svpBits)
open LinftySVP.Algorithm (Program State)
open GDD.Prob (outerMeasure_ne_top outerMeasure_le_one)
open scoped ENNReal

variable {m n T k : ℕ} {S : Program} {Q : Basis m n}

def Good (Q : Basis m n) : Set (Reply n) := {r | ∃ z, r = some z ∧ Shortest Q z}

def Hit (Q : Basis m n) (xs : Tape n) : Prop := ∃ z, some z ∈ xs ∧ Shortest Q z

def error (k : ℕ) : ℝ≥0∞ := ((1 : ℝ≥0∞) / 3) ^ k

theorem kernel_miss (pos : 0 < n) (hQ : LinearIndependent ℚ Q.col) (sol : Trial S Q T) :
    (Decode.kernel S (svpBits Q) T n).toOuterMeasure (Good Q)ᶜ ≤ 1 / 3 := by
  have h := Decode.kernel_success pos hQ sol
  let p := Decode.kernel S (svpBits Q) T n
  change (2 : ℝ≥0∞) / 3 ≤ p.toOuterMeasure (Good Q) at h
  have hp := congrArg ENNReal.toReal (partition p (Good Q))
  rw [ENNReal.toReal_add (outerMeasure_ne_top _ _) (outerMeasure_ne_top _ _)] at hp
  rw [← ENNReal.toReal_le_toReal (by finiteness) (outerMeasure_ne_top _ _)] at h
  change p.toOuterMeasure (Good Q)ᶜ ≤ _
  rw [← ENNReal.toReal_le_toReal (outerMeasure_ne_top _ _) (by finiteness)]
  norm_num [ENNReal.toReal_div] at h hp ⊢
  linarith

theorem miss_power :
    (tapes S Q T k).toOuterMeasure {xs | ¬ Hit Q xs} =
      ((Decode.kernel S (svpBits Q) T n).toOuterMeasure (Good Q)ᶜ) ^ k := by
  rw [← iid_all]
  congr 1
  ext xs
  constructor
  · rintro h r hr ⟨z, rfl, hs⟩
    exact h ⟨z, hr, hs⟩
  · rintro h ⟨z, hz, hs⟩
    exact h _ hz ⟨z, rfl, hs⟩

theorem miss_le (pos : 0 < n) (hQ : LinearIndependent ℚ Q.col) (sol : Trial S Q T) (k : ℕ) :
    (tapes S Q T k).toOuterMeasure {xs | ¬ Hit Q xs} ≤ error k := by
  rw [miss_power]
  exact pow_le_pow_left₀ zero_le (kernel_miss pos hQ sol) _

theorem hit_probability (pos : 0 < n) (hQ : LinearIndependent ℚ Q.col) (sol : Trial S Q T)
    (k : ℕ) : 1 - error k ≤ (tapes S Q T k).toOuterMeasure {xs | Hit Q xs} :=
  success_of_error _ _ (miss_le pos hQ sol k)

open scoped Classical in
/-- On a complete miss the fallback affects the error probability precisely
when the fallback is already optimal. -/
theorem output_error_exact (pos : 0 < n) (tie : Tie n) :
    (output S Q T k pos tie).toOuterMeasure {z | ¬ Shortest Q z} =
      (if _ : Shortest Q (fallback Q pos tie) then 0 else
        ((Decode.kernel S (svpBits Q) T n).toOuterMeasure (Good Q)ᶜ) ^ k) := by
  classical
  rw [output, PMF.toOuterMeasure_map_apply, ← miss_power]
  split
  · next hf =>
      have h : (select Q pos tie) ⁻¹' {z | ¬ Shortest Q z} = ∅ := by
        ext xs
        simp [select_shortest_iff, hf]
      rw [h]
      simp
  · next hf =>
      congr 1
      ext xs
      simp [select_shortest_iff, hf, Hit]

/-- The rule may even be chosen after seeing the entire batch. -/
theorem tape_error (pos : 0 < n) (hQ : LinearIndependent ℚ Q.col) (sol : Trial S Q T)
    (k : ℕ) (rule : Tape n → Tie n) :
    (tapes S Q T k).toOuterMeasure {xs | ¬ Shortest Q (select Q pos (rule xs) xs)} ≤
      ((1 : ℝ≥0∞) / 3) ^ k := by
  refine le_trans ((tapes S Q T k).toOuterMeasure.mono ?_) (miss_le pos hQ sol k)
  rintro xs h ⟨z, hz, hs⟩
  exact h (select_hit Q pos (rule xs) hz hs)

/-- Unconditional error of the selected coefficient tuple. -/
theorem output_error (pos : 0 < n) (hQ : LinearIndependent ℚ Q.col) (sol : Trial S Q T)
    (k : ℕ) (tie : Tie n) :
    (output S Q T k pos tie).toOuterMeasure {z | ¬ Shortest Q z} ≤ ((1 : ℝ≥0∞) / 3) ^ k := by
  rw [output, PMF.toOuterMeasure_map_apply]
  exact tape_error pos hQ sol k (fun _ => tie)

/-- Cost, safety and an actual hit on the same list of guest states. -/
theorem paths_success (pos : 0 < n) (hQ : LinearIndependent ℚ Q.col) (sol : Trial S Q T)
    (k : ℕ) (tie : Tie n) :
    1 - error k ≤ (paths S Q T k).toOuterMeasure {ss |
      let xs := ss.map (decoded Q)
      let z := select Q pos tie xs
      Costs S Q T k ss ∧ Hit Q xs ∧ Safe Q pos z ∧ Shortest Q z} := by
  have h := hit_probability pos hQ sol k
  rw [← paths_map, PMF.toOuterMeasure_map_apply] at h
  refine h.trans ((paths S Q T k).toOuterMeasure_mono ?_)
  rintro ss ⟨hit, hs⟩
  refine ⟨path_costs sol hs, hit, select_safe Q pos tie hQ _, ?_⟩
  obtain ⟨z, hz, best⟩ := hit
  exact select_hit Q pos tie hz best

/-- A continuation only has to discharge its error bound after a good
supported history. Arbitrary behavior on the other histories is charged once. -/
theorem bind_failure_le {α β : Type} (p : PMF α) (K : α → PMF β) (bad : Set α) (E : Set β)
    {e : ℝ≥0∞} (next : ∀ a ∈ p.support, a ∉ bad → (K a).toOuterMeasure E ≤ e) :
    (p.bind K).toOuterMeasure E ≤ p.toOuterMeasure bad + e := by
  classical
  have const : (∑' a, p a * e) = e := by rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
  conv => rhs; rhs; rw [← const]
  rw [← tsum_add]
  apply tsum_le_tsum
  intro a
  change p a * (K a).toOuterMeasure E ≤ bad.indicator p a + p a * e
  by_cases hb : a ∈ bad
  · rw [Set.indicator_of_mem hb]
    exact (mul_le_of_le_one_right zero_le (outerMeasure_le_one _ _)).trans le_self_add
  rw [Set.indicator_of_notMem hb, zero_add]
  by_cases ha : a ∈ p.support
  · exact mul_le_mul_right (next a ha hb) _
  · rw [(p.apply_eq_zero_iff a).mpr ha, zero_mul, zero_mul]

/-- A single query with an arbitrary stochastic customer of both the
complete reply tape and the computed answer. -/
theorem continue_le {α : Type} (pos : 0 < n) (hQ : LinearIndependent ℚ Q.col)
    (sol : Trial S Q T) (k : ℕ) (rule : Tape n → Tie n)
    (K : Tape n → Coeff n → PMF α) (E : Set α) {e : ℝ≥0∞}
    (next : ∀ xs ∈ (tapes S Q T k).support, Hit Q xs →
      let z := select Q pos (rule xs) xs
      Safe Q pos z → Shortest Q z → (K xs z).toOuterMeasure E ≤ e) :
    ((tapes S Q T k).bind (fun xs => K xs (select Q pos (rule xs) xs))).toOuterMeasure E ≤
      error k + e := by
  refine (bind_failure_le _ _ {xs | ¬ Hit Q xs} E ?_).trans
    (add_le_add (miss_le pos hQ sol k) le_rfl)
  intro xs hx h
  have hit : Hit Q xs := not_not.mp h
  apply next xs hx hit (select_safe Q pos _ hQ xs)
  obtain ⟨z, hz, best⟩ := hit
  exact select_hit Q pos _ hz best

#print axioms miss_le
#print axioms hit_probability
#print axioms tape_error
#print axioms bind_failure_le
#print axioms kernel_miss
#print axioms miss_power
#print axioms output_error_exact
#print axioms output_error
#print axioms paths_success
#print axioms continue_le

end CVPRelease.SVPBoost
