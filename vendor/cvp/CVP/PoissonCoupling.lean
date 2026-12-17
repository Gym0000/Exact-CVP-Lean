module

public import CVP.PoissonRoutes
import Mathlib.Tactic.Linarith

/-!
# Coupling the Poisson prefix to a finite, capped execution

Only one finite list is needed for each realized count k. Drawing
max(k,T) entries permits both projections even if k exceeds T.
The resulting law on the actual input is exactly T independent records.
-/

@[expose] public section
noncomputable section

namespace CVP.Poisson

open MeasureTheory PairMoments PairStream
open scoped NNReal ENNReal

variable {α κ : Type*} {m : ℕ}

theorem iid_take (p : PMF α) {n k : ℕ} (h : k ≤ n) :
    (iid p n).map (List.take k) = iid p k := by
  induction k generalizing n with
  | zero =>
    have he : (List.take 0 : List α → List α) = Function.const _ [] :=
      funext fun _ => List.take_zero
    rw [he, PMF.map_const, iid]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [iid, PMF.map_bind, iid, ← ih (Nat.le_of_succ_le_succ h)]
      simp only [PMF.map_comp, Function.comp_def, List.take_succ_cons]

/-- The random count belongs to the proof space only. -/
def source (r : ℝ≥0) (p : PMF α) (T : ℕ) : PMF (ℕ × List α) :=
  (count r).bind fun k => (iid p (max k T)).map (Prod.mk k)

def randomPart (z : ℕ × List α) := z.2.take z.1
def fixedPart (T : ℕ) (z : ℕ × List α) := z.2.take T

theorem random_law (r : ℝ≥0) (p : PMF α) (T : ℕ) :
    (source r p T).map randomPart = stream r p := by
  rw [source, PMF.map_bind, stream]
  apply congrArg (count r).bind
  funext k
  rw [PMF.map_comp]
  exact iid_take p (Nat.le_max_left ..)

theorem fixed_law (r : ℝ≥0) (p : PMF α) (T : ℕ) :
    (source r p T).map (fixedPart T) = iid p T := by
  rw [source, PMF.map_bind]
  refine Eq.trans ?_ ((count r).bind_const (iid p T))
  apply congrArg (count r).bind
  funext k
  rw [PMF.map_comp]
  exact iid_take p (Nat.le_max_right ..)

/-- Prefix compatibility holds pointwise, even outside the support.
The equality case k = T is included. -/
theorem common_prefix (T : ℕ) (z : ℕ × List α) (h : (randomPart z).length ≤ T) :
    randomPart z <+: fixedPart T z := by
  rw [List.prefix_iff_eq_take, fixedPart, List.take_take, Nat.min_eq_left h]
  exact List.prefix_iff_eq_take.mp (List.take_prefix _ _)

theorem markov_count (p : PMF α) (f : α → ℕ) {a : ℝ≥0∞} {T : ℕ} (ht : 0 < T)
    (h : avg p (fun x => (f x : ℝ≥0∞)) ≤ a) :
    p.toOuterMeasure {x | T < f x} ≤ a / T := by
  apply (ENNReal.le_div_iff_mul_le (.inl (Nat.cast_ne_zero.mpr ht.ne'))
    (.inl (ENNReal.natCast_ne_top _))).mpr
  rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
  refine le_trans ?_ h
  apply tsum_le_tsum
  intro x
  dsimp only
  by_cases hx : x ∈ {x | T < f x}
  · rw [Set.indicator_of_mem hx]
    exact mul_le_mul_right (Nat.cast_le.mpr (Nat.le_of_lt hx)) _
  · rw [Set.indicator_of_notMem hx, zero_mul]
    exact zero_le

/-- The equality used for the input tail budget. -/
theorem stream_mean (r : ℝ≥0) (p : PMF α) :
    avg (stream r p) (fun xs => (xs.length : ℝ≥0∞)) = r := by
  have h := avg_map (stream r p) List.length (fun n => (n : ℝ≥0∞))
  rw [length_law] at h
  exact h.symm.trans (first_count r)

variable [DecidableEq κ] (R : Rules α κ)

/-- No exceptional event is hidden in this change of laws. The input
tail and the uncapped root-output tail are the only losses. -/
theorem transfer (r : ℝ≥0) (p : PMF (Record m α)) (good : α → Prop) (T B : ℕ) :
    let before := stream r p
    before.toOuterMeasure {xs | ∃ x ∈ outputs R xs, good x} ≤
      (iid p T).toOuterMeasure {xs | ∃ x ∈ capped R T B xs, good x} +
      (before.toOuterMeasure {xs | T < xs.length} +
        before.toOuterMeasure {xs | B < (outputs R xs).length}) := by
  intro before
  let Ω := ℕ × List (Record m α)
  let hit : Set Ω := {z | ∃ x ∈ capped R T B (fixedPart T z), good x}
  let tooMany : Set Ω := {z | T < (randomPart z).length}
  let tooLong : Set Ω := {z | B < (outputs R (randomPart z)).length}
  have sub : {z : Ω | ∃ x ∈ outputs R (randomPart z), good x} ⊆ hit ∪ (tooMany ∪ tooLong) := by
    intro z hz
    by_cases h : (randomPart z).length ≤ T
    · exact hit_or_overflow R T B (common_prefix T z h) hz
    · exact .inr (.inl (Nat.lt_of_not_le h))
  unfold before
  rw [← random_law r p T, ← fixed_law r p T]
  simp only [PMF.toOuterMeasure_map_apply, Set.preimage_ofPred_eq]
  exact (measure_mono sub).trans ((measure_union_le hit (tooMany ∪ tooLong)).trans
    (add_le_add le_rfl (measure_union_le tooMany tooLong)))

/-- Fixed-input, capped probability, with the input mean calculated
from the literal Poisson law. -/
theorem transfer_markov (r : ℝ≥0) (p : PMF (Record m α)) (good : α → Prop)
    {T B : ℕ} (ht : 0 < T) (hb : 0 < B) {a : ℝ≥0∞}
    (hroot : avg (stream r p) (fun xs => ((outputs R xs).length : ℝ≥0∞)) ≤ a) :
    (stream r p).toOuterMeasure {xs | ∃ x ∈ outputs R xs, good x} ≤
      (iid p T).toOuterMeasure {xs | ∃ x ∈ capped R T B xs, good x} +
      ((r : ℝ≥0∞) / T + a / B) := by
  refine (transfer R r p good T B).trans (add_le_add le_rfl (add_le_add ?_ ?_))
  · exact markov_count _ List.length ht (stream_mean r p).le
  · exact markov_count _ (fun xs => (outputs R xs).length) hb hroot

/-- A first-intensity upper bound on the actual root list supplies the
output budget with the constant test one. -/
theorem root_mean (law : PMF (List (Record m α))) (μ : α → ℝ≥0∞)
    (h : ∀ f, avg (law.map (outputs R)) (fun xs => PairMoments.total xs f) ≤ avg μ f) :
    avg law (fun xs => ((outputs R xs).length : ℝ≥0∞)) ≤ ∑' x, μ x := by
  have one := h (fun _ => 1)
  rw [avg_map] at one
  simpa only [PairMoments.total, List.map_const', List.sum_replicate, nsmul_eq_mul,
    mul_one, avg] using one

private theorem probability_finite {γ : Type*} (q : PMF γ) (A : Set γ) :
    q.toOuterMeasure A ≠ ∞ := by
  apply ne_top_of_le_ne_top ENNReal.one_ne_top
  rw [PMF.toOuterMeasure_apply, ← q.tsum_coe]
  exact tsum_le_tsum (A.indicator_le_self q)

/-- Real probability version of the two losses in the standalone
pairing lemma. Only a finite upper bound for the root expectation
is needed. The input expectation is already discharged. -/
theorem transfer_real (r : ℝ≥0) (p : PMF (Record m α)) (good : α → Prop)
    {T B : ℕ} (ht : 0 < T) (hb : 0 < B) {a : ℝ≥0∞} (ha : a ≠ ∞)
    (hroot : avg (stream r p) (fun xs => ((outputs R xs).length : ℝ≥0∞)) ≤ a) :
    ((stream r p).toOuterMeasure {xs | ∃ x ∈ outputs R xs, good x}).toReal -
      (r : ℝ) / T - a.toReal / B ≤
      ((iid p T).toOuterMeasure {xs | ∃ x ∈ capped R T B xs, good x}).toReal := by
  have ht' : (r : ℝ≥0∞) / T ≠ ∞ :=
    ENNReal.div_ne_top ENNReal.coe_ne_top (Nat.cast_ne_zero.mpr ht.ne')
  have hb' : a / B ≠ ∞ := ENNReal.div_ne_top ha (Nat.cast_ne_zero.mpr hb.ne')
  have hf := ENNReal.add_ne_top.mpr ⟨ht', hb'⟩
  have up := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨probability_finite _ _, hf⟩)
    (transfer_markov R r p good ht hb hroot)
  rw [ENNReal.toReal_add (probability_finite _ _) hf, ENNReal.toReal_add ht' hb',
    ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, ENNReal.coe_toReal] at up
  linarith only [up]

end CVP.Poisson
