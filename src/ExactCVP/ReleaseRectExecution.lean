import ExactCVP.ReleaseRectProgram

/-!
# Observation of the public SVP execution

The definitions in this file are mathematical interpretations of the output
buffer and the observation fuel from `Spec.ExactSVP`. They supply no instructions
to the arithmetic program. A malformed buffer, a failure bit and an answer of
the wrong rank all receive the zero coefficient. Zero cannot pass shortestness.
-/

noncomputable section
namespace CVPRelease.Rect

open LinftySVP.Algorithm (Program State Memory execute run_fuel_independent init loadBits)
open CVP.Parameters GDD.External.SD16 GDD.Prob
open scoped ENNReal

variable {m n : ℕ} {u : Memory} {c : Coeff n}

open Classical in
/-- Only the output memory and expected number of columns are inspected.
Choice is used solely to interpret a canonical answer already stored there. -/
def readCoeff (n : ℕ) (u : Memory) : Coeff n :=
  if h : ∃ v : Coeff n, Spec.Stores u (Spec.answer v) then h.choose else 0

theorem readCoeff_of_stores (h : Spec.Stores u (Spec.answer c)) : readCoeff n u = c := by
  have hex : ∃ v : Coeff n, Spec.Stores u (Spec.answer v) := ⟨c, h⟩
  rw [readCoeff, dite_eq_left hex]
  exact Wire.stores_answer_unique hex.choose_spec h

theorem readCoeff_malformed (h : ¬ ∃ v : Coeff n, Spec.Stores u (Spec.answer v)) :
    readCoeff n u = 0 := by
  rw [readCoeff, dite_eq_right h]

theorem readCoeff_failure (h : Spec.Stores u [false]) : readCoeff n u = 0 :=
  readCoeff_malformed (Wire.stores_failure_no_success h n)

theorem readCoeff_wrong_rank {k : ℕ} {v : Coeff k} (h : Spec.Stores u (Spec.answer v))
    (hne : n ≠ k) : readCoeff n u = 0 := by
  apply readCoeff_malformed
  rintro ⟨w, hw⟩
  exact hne (Wire.stores_answer_recover hw h).1

/-- Exact meaning at every coefficient, distinguishing the stored zero tuple
from the fallback case. Two different canonical tuples cannot be stored. -/
theorem readCoeff_eq_iff :
    readCoeff n u = c ↔ Spec.Stores u (Spec.answer c) ∨
      (c = 0 ∧ ¬ ∃ v : Coeff n, Spec.Stores u (Spec.answer v)) := by
  constructor
  · intro he
    by_cases h : ∃ v : Coeff n, Spec.Stores u (Spec.answer v)
    · obtain ⟨v, hv⟩ := h
      rw [readCoeff_of_stores hv] at he
      exact Or.inl (he ▸ hv)
    · exact Or.inr ⟨he.symm.trans (readCoeff_malformed h), h⟩
  · rintro (h | ⟨rfl, h⟩)
    · exact readCoeff_of_stores h
    · exact readCoeff_malformed h

/-- These two rules uniquely specify the decoder on all memories. -/
theorem readCoeff_unique (f : Memory → Coeff n)
    (ok : ∀ v u, Spec.Stores u (Spec.answer v) → f u = v)
    (bad : ∀ u, (¬ ∃ v : Coeff n, Spec.Stores u (Spec.answer v)) → f u = 0) :
    f = readCoeff n := by
  funext u
  by_cases h : ∃ v : Coeff n, Spec.Stores u (Spec.answer v)
  · obtain ⟨v, hv⟩ := h
    exact (ok v u hv).trans (readCoeff_of_stores hv).symm
  · exact (bad u h).trans (readCoeff_malformed h).symm

/-- A predicate excluding zero sees exactly the canonical replies satisfying it. -/
theorem readCoeff_iff {P : Coeff n → Prop} (h0 : ¬ P 0) :
    P (readCoeff n u) ↔ ∃ v, Spec.Stores u (Spec.answer v) ∧ P v := by
  constructor
  · intro hp
    refine ⟨_, ?_, hp⟩
    exact (readCoeff_eq_iff.mp rfl).resolve_right fun h => h0 (h.1 ▸ hp)
  · rintro ⟨v, hv, hp⟩
    rwa [readCoeff_of_stores hv]

theorem readCoeff_shortest_iff (Q : Spec.Basis m n) :
    Spec.Shortest Q (readCoeff n u) ↔
      ∃ v, Spec.Stores u (Spec.answer v) ∧ Spec.Shortest Q v :=
  readCoeff_iff (P := Spec.Shortest Q) fun h => h.1 rfl

variable (S : Program) (T : Cost) (Q : Spec.Basis m n)

/-- The actual standalone state distribution at one extra observation step. -/
def states : PMF State :=
  execute S (Spec.svpBits Q) (T n (Spec.svpBits Q).length + 1)

/-- A fixed program and cost function provide the entire coefficient law,
including its error paths. No conditioning on successful runs is performed. -/
def replies : PMF (Coeff n) :=
  (states S T Q).map fun s => readCoeff n s.mem

/-- Exact equality in the extended nonnegative reals used by the specification. -/
theorem replies_success_mass :
    (replies S T Q).toOuterMeasure {v | Spec.Shortest Q v} =
      (execute S (Spec.svpBits Q) (T n (Spec.svpBits Q).length + 1)).toOuterMeasure
        {s | ∃ v, Spec.Stores s.mem (Spec.answer v) ∧ Spec.Shortest Q v} := by
  rw [replies, PMF.toOuterMeasure_map_apply, states]
  apply congrArg (execute S _ _).toOuterMeasure
  ext s
  exact readCoeff_shortest_iff Q

theorem replies_success_prob :
    eventProb (replies S T Q) {v | Spec.Shortest Q v} =
      eventProb (states S T Q) {s | ∃ v, Spec.Stores s.mem (Spec.answer v) ∧ Spec.Shortest Q v} :=
  congrArg ENNReal.toReal (replies_success_mass S T Q)

variable {S : Program} {ρ : ℝ} (hS : Spec.ExactSVP S ρ)

/-- Select one uniform witness before any matrix, rank, residue or target is given. -/
def cost : Cost := hS.choose

theorem cost_rate : HasRate (cost hS) ρ := hS.choose_spec.1

theorem query_trial (hn : 0 < n) (hQ : LinearIndependent ℚ Q.col) :
    Spec.Trial S (Spec.svpBits Q) (cost hS n (Spec.svpBits Q).length)
      (fun _ => True) (fun u => ∃ v, Spec.Stores u (Spec.answer v) ∧ Spec.Shortest Q v) :=
  hS.choose_spec.2 m n Q hn hQ

/-- The real probability is at least the public threshold. The specification
permits a larger value and places no promise on the remaining outputs. -/
theorem query_success (hn : 0 < n) (hQ : LinearIndependent ℚ Q.col) :
    (2 : ℝ) / 3 ≤ eventProb (replies S (cost hS) Q) {v | Spec.Shortest Q v} := by
  rw [replies_success_prob, eventProb]
  have h := ENNReal.toReal_mono (outerMeasure_ne_top (states S (cost hS) Q) _)
    (query_trial Q hS hn hQ).2
  simpa only [ENNReal.toReal_div, ENNReal.toReal_ofNat] using h

/-- Time and sparse peak are charged on every supported run of the same law. -/
theorem query_resources (hn : 0 < n) (hQ : LinearIndependent ℚ Q.col)
    (s : State) (hs : s ∈ (states S (cost hS) Q).support) :
    s.halted = true ∧ s.time ≤ cost hS n (Spec.svpBits Q).length ∧
      s.peak ≤ cost hS n (Spec.svpBits Q).length := by
  obtain ⟨hh, ht, hp, _⟩ := (query_trial Q hS hn hQ).1 s hs
  exact ⟨hh, ht, hp⟩

/-- Observing later gives the very same state distribution, including failures. -/
theorem states_later (hn : 0 < n) (hQ : LinearIndependent ℚ Q.col)
    {fuel : ℕ} (hle : cost hS n (Spec.svpBits Q).length + 1 ≤ fuel) :
    execute S (Spec.svpBits Q) fuel = states S (cost hS) Q :=
  run_fuel_independent S (init (loadBits (Spec.svpBits Q))) hle
    fun s hs => (query_resources Q hS hn hQ s hs).1

end CVPRelease.Rect
