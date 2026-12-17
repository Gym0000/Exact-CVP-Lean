import Mathlib

/-!
# A finite uniform draw followed by a conditional attempt

The guard examines an integer charge before requesting the attempt. A retained
record includes its draw, so the success event, actual work and even the
interpretation of an answer may all depend on that draw. The inner law need
not have a finite result type.
-/

namespace CVPRelease.Truncate

open Finset
open scoped ENNReal

variable {Ω α β : Type*}

/-- Strict timeout. At equality the thunk is evaluated. -/
def gate (budget price : ℕ) (abort : β) (run : Unit → β) : β :=
  if 16 * budget < price then abort else run ()

theorem gate_at_limit (B : ℕ) (abort : β) (run : Unit → β) :
    gate B (16 * B) abort run = run () := ite_eq_right (lt_irrefl _)

theorem gate_above_limit (B : ℕ) (abort : β) (run : Unit → β) :
    gate B (16 * B + 1) abort run = abort := ite_eq_left (Nat.lt_succ_self _)

/-- Apply the same guard to a completed record, for comparison of laws. -/
def retain (B : ℕ) (cost : Ω → ℕ) (r : Ω × α) : Option (Ω × α) :=
  gate B (cost r.1) none (fun _ => some r)

/-- Timeout never counts. All other records are judged by the given event. -/
def hits (good : Ω → Set α) : Set (Option (Ω × α)) :=
  {r | match r with
    | none => False
    | some (ω, a) => a ∈ good ω}

@[simp] theorem none_not_hits (good : Ω → Set α) : none ∉ hits good := id

@[simp] theorem some_hits (good : Ω → Set α) (ω : Ω) (a : α) :
    some (ω, a) ∈ hits good ↔ a ∈ good ω := Iff.rfl

noncomputable section

theorem event_ne_top (p : PMF α) (s : Set α) : p.toOuterMeasure s ≠ ⊤ := by
  have one := (p.toOuterMeasure_apply_eq_one_iff Set.univ).mpr (Set.subset_univ _)
  exact ne_top_of_le_ne_top ENNReal.one_ne_top
    ((p.toOuterMeasure.mono (Set.subset_univ s)).trans_eq one)

/-- The draw is uniform on the entire finite type. -/
def uniform (Ω : Type*) [Fintype Ω] [Nonempty Ω] : PMF Ω :=
  PMF.ofFintype (fun _ => (Fintype.card Ω : ℝ≥0∞)⁻¹) (by
    rw [sum_const, card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_pos.ne') (by finiteness))

/-- The attempted law is left intact on cheap draws, including its error paths. -/
def branch (B : ℕ) (cost : Ω → ℕ) (attempt : Ω → PMF α) (ω : Ω) :
    PMF (Option (Ω × α)) :=
  gate B (cost ω) (PMF.pure none) fun _ => (attempt ω).map fun a => some (ω, a)

variable [Fintype Ω] [Nonempty Ω]

theorem uniform_apply (ω : Ω) :
    uniform Ω ω = (Fintype.card Ω : ℝ≥0∞)⁻¹ := rfl

theorem mem_uniform (ω : Ω) : ω ∈ (uniform Ω).support := by
  rw [PMF.mem_support_iff, uniform_apply]
  exact ENNReal.inv_ne_zero.mpr (by finiteness)

theorem uniform_average (f : Ω → PMF α) (s : Set α) :
    ((uniform Ω).bind f |>.toOuterMeasure s).toReal =
      (∑ ω, ((f ω).toOuterMeasure s).toReal) / (Fintype.card Ω : ℝ) := by
  rw [PMF.toOuterMeasure_bind_apply, tsum_fintype]
  simp only [uniform_apply, ← Finset.mul_sum]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun i _ => event_ne_top (f i) s), div_eq_inv_mul]

/-- No resampling or normalization after timeout. -/
def cut (B : ℕ) (cost : Ω → ℕ) (attempt : Ω → PMF α) : PMF (Option (Ω × α)) :=
  (uniform Ω).bind (branch B cost attempt)

variable (B : ℕ) (cost : Ω → ℕ) (attempt : Ω → PMF α)

/-- For analysis one may sample a full record first, then replace expensive
records by the timeout atom. This also identifies the coupling when work
and success are correlated. The definition of `cut` tests the charge first. -/
theorem cut_eq_map :
    cut B cost attempt =
      ((uniform Ω).bind fun ω => (attempt ω).map (ω, ·)).map (retain B cost) := by
  rw [cut, PMF.map_bind]
  congr 1
  funext ω
  rw [PMF.map_comp, branch, gate]
  by_cases h : 16 * B < cost ω
  · rw [ite_eq_left h]
    have eq : retain B cost ∘ (fun a : α => (ω, a)) =
        Function.const α (none : Option (Ω × α)) := by
      funext a
      exact ite_eq_left h
    rw [eq, PMF.map_const]
  · rw [ite_eq_right h]
    congr 1
    funext a
    exact (ite_eq_right h).symm

theorem cut_average (good : Ω → Set α) :
    ((cut B cost attempt).toOuterMeasure (hits good)).toReal =
      (∑ ω, if 16 * B < cost ω then 0 else ((attempt ω).toOuterMeasure (good ω)).toReal) /
        (Fintype.card Ω : ℝ) := by
  rw [cut, uniform_average]
  refine congrArg (· / (Fintype.card Ω : ℝ)) (sum_congr rfl fun ω _ => ?_)
  by_cases h : 16 * B < cost ω
  · simp [branch, gate, h]
  · rw [branch, gate, ite_eq_right h, ite_eq_right h, PMF.toOuterMeasure_map_apply]
    rfl

theorem mem_cut_iff (ω : Ω) (a : α) :
    some (ω, a) ∈ (cut B cost attempt).support ↔
      cost ω ≤ 16 * B ∧ a ∈ (attempt ω).support := by
  rw [cut, PMF.mem_support_bind_iff]
  constructor
  · rintro ⟨d, _, hd⟩
    unfold branch gate at hd
    split at hd
    · simp at hd
    · next h =>
      obtain ⟨b, hb, eq⟩ := (PMF.mem_support_map_iff ..).mp hd
      cases eq
      exact ⟨le_of_not_gt h, hb⟩
  · rintro ⟨h, ha⟩
    refine ⟨ω, mem_uniform _, ?_⟩
    rw [branch, gate, ite_eq_right (not_lt.mpr h)]
    exact (PMF.mem_support_map_iff ..).mpr ⟨a, ha, rfl⟩

theorem timeout_iff :
    none ∈ (cut B cost attempt).support ↔ ∃ ω, 16 * B < cost ω := by
  rw [cut, PMF.mem_support_bind_iff]
  constructor
  · rintro ⟨ω, _, hω⟩
    refine ⟨ω, ?_⟩
    by_contra h
    simp [branch, gate, h] at hω
  · rintro ⟨ω, h⟩
    exact ⟨ω, mem_uniform _, by simp [branch, gate, h]⟩

/-- A deterministic envelope controls all realized work, even on a wrong answer. -/
theorem retained_bound (work : Ω → α → ℕ)
    (bound : ∀ ω, ∀ a ∈ (attempt ω).support, work ω a ≤ cost ω)
    (ω : Ω) (a : α) (h : some (ω, a) ∈ (cut B cost attempt).support) :
    work ω a ≤ 16 * B := by
  obtain ⟨hc, ha⟩ := (mem_cut_iff B cost attempt ω a).mp h
  exact (bound ω a ha).trans hc

end

#print axioms gate
#print axioms gate_at_limit
#print axioms gate_above_limit
#print axioms retain
#print axioms hits
#print axioms none_not_hits
#print axioms some_hits
#print axioms event_ne_top
#print axioms uniform
#print axioms uniform_apply
#print axioms mem_uniform
#print axioms uniform_average
#print axioms branch
#print axioms cut
#print axioms cut_eq_map
#print axioms cut_average
#print axioms mem_cut_iff
#print axioms timeout_iff
#print axioms retained_bound

end CVPRelease.Truncate
