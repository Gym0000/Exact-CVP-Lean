import ExactCVP.ReleaseCorrSpaceWords

/-! # Exact first return and deterministic prefixes in an arbitrary host -/

namespace CVPRelease.CorrSpace

open LinftySVP.Algorithm (Program State Instr run run_one step step_deterministic
  deterministicState instructionCost)
open LinftySVP.Algorithm.Structured (At)
open Spec (Basis Coeff)

variable {m n j : ℕ} {p : Plan} {P : Program} {s z y : State}
  {B : Basis m n} {t : Fin m → ℚ} {us roots : List (Coeff n)}

theorem program_clean (pc : ℕ) : (spaceProgram pc).all Pilot.Relay.oldClean = true := rfl

/-- Used only to localize fetches in the proof. -/
private def padded (pc : ℕ) : Program := List.replicate pc .halt ++ spaceProgram pc

private theorem padded_fetch (e : Execution p B t us roots (padded s.pc) s z)
    (lt : j < ticks m n us.length) (path : run (padded s.pc) j s = PMF.pure y) :
    s.pc ≤ y.pc ∧ y.pc < s.pc + 66 ∧ y.halted = false ∧
    ∃ i : Instr, (padded s.pc)[y.pc]? = some i ∧ i ≠ .halt ∧
      (∀ a, i ≠ .randBit a) ∧ ∀ Q, At Q s.pc (spaceProgram s.pc) → Q[y.pc]? = some i := by
  have live := (e.during (v := y) lt.le (by rw [path]; simp)).1
  have next (v : State) (h : step (padded s.pc) y = PMF.pure v) : v.halted = false := by
    refine (e.during (v := v) (j := j+1) lt ?_).1
    rw [Input.continue_run path, run_one, h]
    simp
  cases get : (padded s.pc)[y.pc]? with
  | none =>
    have bad := next {y with halted := true} (by
      simp [FasterSVP.RAM.step, live, get])
    contradiction
  | some i =>
    have nh : i ≠ .halt := by
      rintro rfl
      have bad := next _ (LinftySVP.Algorithm.step_halt _ _ live get)
      contradiction
    have hi := (List.getElem?_eq_some_iff.mp get).choose
    simp only [padded, List.length_append, List.length_replicate, length] at hi
    have lo : s.pc ≤ y.pc := by
      by_contra! h
      rw [padded, List.getElem?_append_left (by simpa using h), List.getElem?_replicate,
        ite_eq_left h, Option.some.injEq] at get
      exact nh get.symm
    have idx : y.pc - s.pc < (spaceProgram s.pc).length := by rw [length]; omega
    have at0 : At (padded s.pc) s.pc (spaceProgram s.pc) := Correction.at_pad _ _
    have found := at0 _ idx
    rw [Nat.add_sub_of_le lo, get] at found
    have ok := List.all_eq_true.mp (program_clean s.pc) i (List.mem_of_getElem? found.symm)
    refine ⟨lo, hi, live, i, rfl, nh, fun _ => by rintro rfl; contradiction, fun Q atQ => ?_⟩
    have f := atQ _ idx
    rw [Nat.add_sub_of_le lo] at f
    exact f.trans found.symm

/-- Before the exact return tick, the same state is reached in every
host, with the PC strictly inside the text. -/
theorem prefix_uniform (h : Entry p B t us roots s.mem) (live : s.halted = false)
    (le : j ≤ ticks m n us.length) :
    ∃ y : State, (∀ Q, At Q s.pc (spaceProgram s.pc) → run Q j s = PMF.pure y) ∧
      y.halted = false ∧ (j < ticks m n us.length → s.pc ≤ y.pc ∧ y.pc < s.pc + 66) := by
  have at0 : At (padded s.pc) s.pc (spaceProgram s.pc) := Correction.at_pad _ _
  obtain ⟨out, e⟩ := space_placed h live at0
  have uniform : ∃ v, ∀ Q, At Q s.pc (spaceProgram s.pc) → run Q j s = PMF.pure v := by
    induction j with
    | zero => exact ⟨s, fun _ _ => rfl⟩
    | succ j ih =>
      obtain ⟨v, path⟩ := ih (Nat.le_of_succ_le le)
      obtain ⟨_, _, running, i, _, nh, nr, fetch⟩ := padded_fetch e le (path _ at0)
      refine ⟨deterministicState v i, fun Q atQ => ?_⟩
      rw [Input.continue_run (path Q atQ), run_one]
      exact step_deterministic Q v i running (fetch Q atQ) nh nr
  obtain ⟨v, path⟩ := uniform
  have run0 := path _ at0
  refine ⟨v, path, (e.during le (v := v) (by rw [run0]; simp)).1, fun hj => ?_⟩
  have valid := padded_fetch e hj run0
  exact ⟨valid.1, valid.2.1⟩

/-- The measured elapsed time is the sum of instruction charges along
the actual path. This local equation also applies to the final step. -/
theorem prefix_step (h : Entry p B t us roots s.mem) (live : s.halted = false)
    (place : At P s.pc (spaceProgram s.pc)) (lt : j < ticks m n us.length) :
    ∃ v : State, ∃ i : Instr, run P j s = PMF.pure v ∧ v.halted = false ∧
      s.pc ≤ v.pc ∧ v.pc < s.pc+66 ∧ P[v.pc]? = some i ∧ i ≠ .halt ∧
      (∀ d, i ≠ .randBit d) ∧ run P (j+1) s = PMF.pure (deterministicState v i) ∧
      (deterministicState v i).time = v.time + instructionCost v.mem i := by
  have at0 : At (padded s.pc) s.pc (spaceProgram s.pc) := Correction.at_pad _ _
  obtain ⟨out, e⟩ := space_placed h live at0
  obtain ⟨v, path, _, _⟩ := prefix_uniform h live lt.le
  obtain ⟨lo, hi, hs, i, _, nh, nr, fetch⟩ := padded_fetch e lt (path _ at0)
  refine ⟨v, i, path _ place, hs, lo, hi, fetch _ place, nh, nr, ?_, rfl⟩
  rw [Input.continue_run (path _ place), run_one]
  exact step_deterministic P v i hs (fetch _ place) nh nr

/-- A single list of real charges pays for the run. At every earlier
tick the caller can recover the exact cumulative cost from the same
charges. No padding or assumed cost per instruction enters the equality. -/
theorem elapsed (h : Entry p B t us roots s.mem) (live : s.halted = false)
    (place : At P s.pc (spaceProgram s.pc)) (e : Execution p B t us roots P s z) :
    let k := ticks m n us.length
    ∃ c : ℕ → ℕ,
      (∀ j < k, ∃ v : State, ∃ i : Instr, run P j s = PMF.pure v ∧
        P[v.pc]? = some i ∧ c j = instructionCost v.mem i) ∧
      (∀ j ≤ k, ∀ v ∈ (run P j s).support, v.time = s.time + ∑ l ∈ Finset.range j, c l) ∧
      z.time = s.time + ∑ l ∈ Finset.range k, c l ∧
      (∑ l ∈ Finset.range k, c l) ≤ wireBudget p B t us roots.length s.pc := by
  intro k
  have prices (j : ℕ) : ∃ a : ℕ, j < k →
      ∃ v : State, ∃ i : Instr, run P j s = PMF.pure v ∧ P[v.pc]? = some i ∧
        a = instructionCost v.mem i ∧ run P (j+1) s = PMF.pure (deterministicState v i) := by
    by_cases lt : j < k
    · obtain ⟨v, i, path, _, _, _, get, _, _, next, _⟩ := prefix_step h live place lt
      exact ⟨_, fun _ => ⟨v, i, path, get, rfl, next⟩⟩
    · exact ⟨0, fun contra => (lt contra).elim⟩
  choose c cost using prices
  have sums (j : ℕ) (le : j ≤ k) (v : State) (hv : v ∈ (run P j s).support) :
      v.time = s.time + ∑ l ∈ Finset.range j, c l := by
    induction j generalizing v with
    | zero =>
      obtain rfl : v = s := (PMF.mem_support_pure_iff _ _).mp hv
      simp
    | succ j ih =>
      obtain ⟨w, i, path, _, price, next⟩ := cost j le
      rw [next, PMF.mem_support_pure_iff] at hv
      subst v
      change w.time + instructionCost w.mem i = _
      rw [ih (Nat.le_of_succ_le le) w (by rw [path]; simp), Finset.sum_range_succ,
        price, Nat.add_assoc]
  have final := sums k le_rfl z (by rw [e.law]; simp)
  refine ⟨c, ?_, sums, final, Nat.le_of_add_le_add_left (final.ge.trans (wire_time e))⟩
  intro j hj
  obtain ⟨v, i, path, fetch, pay, _⟩ := cost j hj
  exact ⟨v, i, path, fetch, pay⟩

#print axioms program_clean
#print axioms prefix_uniform
#print axioms prefix_step
#print axioms elapsed

end CVPRelease.CorrSpace
