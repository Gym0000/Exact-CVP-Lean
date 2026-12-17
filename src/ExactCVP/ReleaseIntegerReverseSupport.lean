import ExactCVP.ReleaseIntegerReverseCoin
import ExactCVP.ReleaseIntegerReverseSuffix

/-!
# Support and reachable states of the integer sampler

A legal proposal can have a zero ticket. Reachability uses precisely the
later coordinates with positive tickets, while the arithmetic bounds for
a reachable center must cover even those proposals that will be rejected.
-/

namespace CVPRelease.IntegerReverse

open GDD.Sampling
open Scalar (Tape)
open ScalarBounds (ratBits coinBits)
open IntegerSampler (ticket)

variable {d w p : ℕ} {q : Fin d → ℚ} {c : Fin d → State d → ℚ}

theorem attempt_pos_iff {q : ℚ} (hq : 0 < q) (a δ : ℚ) (k : ℤ) :
    0 < (attemptLaw q a δ (some k)).toReal ↔
      k ∈ scalarWindow (.shifted a) (scalarCeilWidth q) (scalarBudgetT δ) ∧
      0 < ticket q a (scalarBudgetCoinBits δ) k := by
  rw [attempt_mass hq]
  by_cases h : k ∈ scalarWindow (.shifted a) (scalarCeilWidth q) (scalarBudgetT δ)
  · rw [Set.indicator_of_mem h, and_iff_right h, div_pos_iff_of_pos_right (by positivity),
      div_pos_iff_of_pos_right (by positivity)]
    exact_mod_cast Iff.rfl
  · simp [h]

private theorem mass_pos_iff (A : PMF (Option ℤ)) (m k : ℤ) {n : ℕ} (hn : 0 < n)
    (hm : 0 < (A (some m)).toReal) :
    0 < (∑ j ∈ Finset.range n, (A none).toReal ^ j) * (A (some k)).toReal +
      (if k = m then (A none).toReal ^ n else 0) ↔ 0 < (A (some k)).toReal := by
  have hg : 0 < ∑ j ∈ Finset.range n, (A none).toReal ^ j := by
    refine Finset.sum_pos' (fun _ _ => pow_nonneg ENNReal.toReal_nonneg _) ?_
    exact ⟨0, Finset.mem_range.mpr hn, by simp⟩
  by_cases hk : k = m
  · subst k
    rw [ite_eq_left (rfl : m = m)]
    exact iff_of_true (add_pos_of_pos_of_nonneg (mul_pos hg hm)
      (pow_nonneg ENNReal.toReal_nonneg _)) hm
  · rw [ite_eq_right hk, add_zero, mul_pos_iff_of_pos_left hg]

/-- Modal fallback adds no new point to the support because the mode is
itself accepted with strictly positive probability on the first try. -/
theorem kernel_support (hq : ∀ i, 0 < q i) (p : ℕ) (c : Fin d → State d → ℚ)
    (i : Fin d) (z : State d) (k : ℤ) :
    k ∈ (kernel p q c i z).support ↔
      k ∈ scalarWindow (.shifted (c i z)) (scalarCeilWidth (q i)) (scalarBudgetT (1 / 2 ^ p)) ∧
      0 < ticket (q i) (c i z) (coinBits p) k := by
  have hpos : k ∈ (kernel p q c i z).support ↔ 0 < (kernel p q c i z k).toReal := by
    rw [PMF.mem_support_iff, ENNReal.toReal_pos_iff,
      and_iff_left (lt_top_iff_ne_top.mpr (PMF.apply_ne_top _ _)), pos_iff_ne_zero]
  rw [hpos, kernel_mass, ← ScalarBounds.scalarBudgetCoinBits_eq, ← attempt_pos_iff (hq i)]
  refine mass_pos_iff _ _ _ (ScalarBounds.attempts_pos p) ?_
  rw [attempt_mode (hq i)]
  positivity

/-- The reverse output support is determined without quantifying over tapes. -/
theorem supported_iff (hq : ∀ i, 0 < q i) (p : ℕ) (c : Fin d → State d → ℚ) (z : State d) :
    z ∈ (reversePMF 0 d (kernel p q c)).support ↔ ∀ i,
      let a := c i (before i z)
      z i ∈ scalarWindow (.shifted a) (scalarCeilWidth (q i)) (scalarBudgetT (1 / 2 ^ p)) ∧
        0 < ticket (q i) a (coinBits p) (z i) := by
  rw [Reverse.reversePMF_support]
  exact forall_congr' fun i => kernel_support hq p c i _ _

theorem support_iff (hq : ∀ i, 0 < q i) (hw : ∀ i, ratBits (q i) ≤ w)
    (hp : 1 ≤ p) (c : Fin d → State d → ℚ) (z : State d) :
    z ∈ (reversePMF 0 d (kernel p q c)).support ↔
      ∃ x : Tape (tapeBits d w p), program w p q c x = z := by
  rw [← program_law hq hw hp, PMF.mem_support_map_iff]
  simp [PMF.mem_support_iff, Draw.uniform_apply]

/-- A reachable center argument is a positive-mass zero-filled suffix. -/
def Reachable (p : ℕ) (q : Fin d → ℚ) (c : Fin d → State d → ℚ)
    (i : Fin d) (v : State d) : Prop :=
  v ∈ ((reversePMF 0 d (kernel p q c)).map (before i)).support

theorem reachable_suffix (p : ℕ) (q : Fin d → ℚ) (c : Fin d → State d → ℚ)
    (i : Fin d) (z : State d) :
    Reachable p q c i (before i z) ↔
      ∀ j, i < j → z j ∈ (kernel p q c j (before j z)).support :=
  suffix_support _ _ _

theorem reachable_iff (hq : ∀ i, 0 < q i) (hw : ∀ i, ratBits (q i) ≤ w)
    (hp : 1 ≤ p) (c : Fin d → State d → ℚ) (i : Fin d) (v : State d) :
    Reachable p q c i v ↔
      ∃ x : Tape (tapeBits d w p), before i (program w p q c x) = v := by
  rw [Reachable, ← program_law hq hw hp, PMF.map_comp, PMF.mem_support_map_iff]
  simp [PMF.mem_support_iff, Draw.uniform_apply]

/-- A test involving only integer tickets and window membership at later positions. -/
theorem reachable_tickets (hq : ∀ i, 0 < q i) (p : ℕ) (c : Fin d → State d → ℚ)
    (i : Fin d) (z : State d) :
    Reachable p q c i (before i z) ↔ ∀ j, i < j →
      let a := c j (before j z)
      z j ∈ scalarWindow (.shifted a) (scalarCeilWidth (q j)) (scalarBudgetT (1 / 2 ^ p)) ∧
        0 < ticket (q j) a (coinBits p) (z j) := by
  rw [reachable_suffix]
  simp only [kernel_support hq]

/-- The conditional distribution of the implemented tape reader itself. -/
theorem program_conditional_mass (hq : ∀ i, 0 < q i) (hw : ∀ i, ratBits (q i) ≤ w)
    (hp : 1 ≤ p) (z : State d) (i : Fin d) (hr : Reachable p q c i (before i z)) :
    let μ := (Draw.uniform (Tape (tapeBits d w p))).map (program w p q c)
    (μ.map (suffix i.val)) (suffix i.val z) / (μ.map (before i)) (before i z) =
      kernel p q c i (before i z) (z i) := by
  rw [program_law hq hw hp]
  exact conditional_mass _ _ _ hr

/-- Exactly the center-size condition required on the way down the tape. -/
def CenterWidth (p : ℕ) (q : Fin d → ℚ) (c : Fin d → State d → ℚ) (u : ℕ) : Prop :=
  ∀ i v, Reachable p q c i v → ratBits (c i v) ≤ u

theorem centerWidth_iff {u : ℕ} :
    CenterWidth p q c u ↔ ∀ i z, (∀ j, i < j → z j ∈ (kernel p q c j (before j z)).support) →
      ratBits (c i (before i z)) ≤ u := by
  constructor
  · exact fun h i z hz => h i _ ((reachable_suffix ..).mpr hz)
  · intro h i v hv
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).mp hv
    exact h i z fun j _ => (Reverse.reversePMF_support _ _).mp hz j

theorem centerWidth_tape_iff {u : ℕ} (hq : ∀ i, 0 < q i) (hw : ∀ i, ratBits (q i) ≤ w)
    (hp : 1 ≤ p) :
    CenterWidth p q c u ↔ ∀ (x : Tape (tapeBits d w p)) i,
      ratBits (c i (before i (program w p q c x))) ≤ u := by
  constructor
  · exact fun h x i => h i _ ((reachable_iff hq hw hp c i _).mpr ⟨x, rfl⟩)
  · intro h i v hv
    obtain ⟨x, rfl⟩ := (reachable_iff hq hw hp c i v).mp hv
    exact h x i

#print axioms attempt_pos_iff
#print axioms mass_pos_iff
#print axioms kernel_support
#print axioms Reachable
#print axioms reachable_tickets
#print axioms CenterWidth
#print axioms centerWidth_tape_iff

end CVPRelease.IntegerReverse
