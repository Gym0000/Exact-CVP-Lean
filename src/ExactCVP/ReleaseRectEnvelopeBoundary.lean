import ExactCVP.ReleaseRectEnvelopeRate

/-! # Boundary tests for the cost and the physical cursor -/
namespace CVPRelease.RectEnvelope.Boundary

open CVP.Parameters (paper paper_fits)
open LinftySVP.Algorithm (Program State init_wellFormed run)
open RectSetup.Boundary (data rows shift words bases)
open RectSetup.Boundary renaming cleared → images
open RecoverRows.Boundary (caller)
open RSA.RAM.Lib.Compose (apart_disjoint)

/-- The two row orders do not even have the same length. Magnitudes
come from signed source words, including the negative shift. -/
theorem signed_inputs : images.Bounded 1 ∧ RecoverRows.Width data rows shift 3 ∧
    RectSetup.rowWidth images rows shift = 4 ∧ RectSetup.coeffWidth data rows shift = 3 ∧
    debit paper 1 1 2 3 = 6 := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i j; fin_cases i; fin_cases j; decide
  · intro i; fin_cases i; decide
  · intro i; fin_cases i; decide
  · intro i j; fin_cases i <;> fin_cases j <;> decide
  · intro i j; fin_cases i; fin_cases j; decide
  · intro i; fin_cases i; decide
  all_goals decide

def reserved : RectSetup.Bank := {bases with free := 351}

def shifted (old : ℕ → ℤ) (i : ℕ) :=
  if 285 ≤ i then old i else if i = 126 then (351 : ℤ) else words old i

theorem raw (old : ℕ → ℤ) :
    RectSetup.Raw reserved images data rows shift (caller 351 (shifted old)).mem := by
  have prior := RectSetup.Boundary.signed old
  refine ⟨?_, ?_, prior.represents, ?_, RecoverRows.Boundary.clean 351 (shifted old)⟩
  · constructor
    all_goals first | exact apart_disjoint (.inl (by decide)) | constructor <;> decide
  · constructor <;> rfl
  · have keep (i : ℕ) (lo : 265 ≤ i) (hi : i < bases.free) :
        (caller 351 (shifted old)).mem i = (caller 285 (words old)).mem i := by
      change i < 285 at hi
      change (if i < 351 then shifted old i else 0) = (if i < 285 then words old i else 0)
      rw [ite_eq_left (by omega), ite_eq_left hi, shifted, ite_eq_right (by omega), ite_eq_right (by omega)]
    have payload := prior.data.keep prior.space keep
    exact ⟨payload.coeff, payload.mid, payload.diff, payload.other, payload.shift,
      payload.x, payload.y, payload.z⟩

/-- Two instructions precede setup, and the first instruction after
the entire image would destroy the returned frontier. -/
def host (Z : Program) : Program :=
  [.halt, .halt] ++ RectSetup.program 2 Z ++ [.const 111 (-1), .halt]

theorem here (Z : Program) :
    Guest.Placed (host Z) 2 (RectSetup.program 2 Z) ∧
    (host Z)[2+(RectSetup.program 2 Z).length]? = some (.const 111 (-1)) := by
  constructor
  · intro i hi
    rw [host, List.getElem?_append_left (by simp; omega),
      List.getElem?_append_right (by simp)]
    simp
  · rw [host, List.getElem?_append_right (by simp; omega)]
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.sub_self]
    rfl

/-- A deterministic setup from dirty memory with no solver premise.
The 66 reserved words include address 350. -/
theorem reserved_setup (old : ℕ → ℤ) (Z : Program) :
    let s := caller 351 (shifted old)
    ∃ t : State, run (host Z) 33 s = PMF.pure t ∧ t.pc = 40 ∧ t.mem 111 = 352 ∧
      t.mem 350 = old 350 ∧ Guest.Clean 351 t.mem ∧
      Guest.Placed (host Z) t.pc (RecoverRows.program t.pc Z) := by
  intro s
  obtain ⟨t, setup, next⟩ := RectSetup.handoff (s := s) (raw old) rfl
    (init_wellFormed s.mem) (here Z).1
  have keep := setup.path.frame 350 (by rw [RectSetup.mem_writes]; decide)
  exact ⟨t, setup.run_eq, setup.physical.pc, setup.published.inputs.pad,
    keep, ((raw old).keep setup.path.frame).clean, next⟩

/-- Increase the clock at side two only. The resulting nonmonotone
clock is valid for the very same signed calls, including error paths. -/
def spike (T : ℕ → ℕ) (j : ℕ) := if j = 2 then T j + (T 3 + 1) else T j

theorem spiked {Z : Program} {T : ℕ → ℕ} {K : ℕ} (calls : Signed.Calls Z T)
    (rate : ∀ j : ℕ, 2 ≤ j → (T j : ℝ) ≤ K * (j : ℝ) ^ (3 - 1/648 : ℝ)) :
    ¬ Monotone (spike T) ∧ Signed.Calls Z (spike T) ∧
      ∀ j : ℕ, 2 ≤ j → (spike T j : ℝ) ≤
        ((K + (T 3 + 1) : ℕ) : ℝ) * (j : ℝ) ^ (3 - 1/648 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro mono
    have le := mono (show 2 ≤ (3:ℕ) by decide)
    simp [spike] at le
    omega
  · intro j query valid
    obtain ⟨b, correct, guarantee⟩ := calls j query valid
    exact ⟨b, correct, Vote.decision_guarantee (guarantee.trial.later
      (by unfold spike; split <;> omega))⟩
  · intro j hj
    have one : 1 ≤ (j : ℝ) ^ (3 - 1/648 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ j)) (by norm_num)
    have bound : spike T j ≤ T j + (T 3 + 1) := by unfold spike; split <;> omega
    refine (Nat.cast_le.mpr bound).trans ?_
    rw [Nat.cast_add, Nat.cast_add K, add_mul]
    exact add_le_add (rate j hj) (le_mul_of_one_le_right (Nat.cast_nonneg _) one)

/-- The entire real, relocated rectangle is paid at exact balance.
All 66 caller words survive, and no continuation instruction has run. -/
theorem exact_credit (old : ℕ → ℤ) {Z : Program} {T : ℕ → ℕ} {K : ℕ}
    (calls : Signed.Calls Z T)
    (rate : ∀ j : ℕ, 2 ≤ j → (T j : ℝ) ≤ K * (j : ℝ) ^ (3 - 1/648 : ℝ)) :
    let s := caller 351 (shifted old)
    let k := K + (T 3 + 1)
    ∃ ν, Paid (host Z) Z (spike T) paper k 1 3 2 9 285 6 285 reserved
      images data rows shift s ν ∧
      ∀ y ∈ ν.support, y.ticks + 1 ≤ 7 * Unit paper k Z 1 1 1 3 2 9 ∧
        (host Z)[y.state.pc]? = some (.const 111 (-1)) ∧
        (∀ i, 285 ≤ i → i < 351 → y.state.mem i = old i) ∧
        ∃ j : ℕ, y.state.mem 111 = (j : ℤ) ∧ 352 ≤ j ∧
          j ≤ 285 + capacity paper 1 1 1 3 ∧ Guest.Clean j y.state.mem ∧
          Cursor paper 1 1 1 3 9 285 0 j := by
  intro s k
  obtain ⟨_, calls', rate'⟩ := spiked calls rate
  have cur : Cursor paper 1 1 1 3 9 285 6 285 := Cursor.initial (by decide) (by decide)
  obtain ⟨μ, paid⟩ := execute (s := s) (P := 2) paper_fits calls' rate' (raw old) rfl
    (init_wellFormed s.mem) (here Z).1 (by constructor <;> decide) signed_inputs.1
    signed_inputs.2.1 (by change (2 : ℕ).size ≤ 2; decide) cur (by decide) le_rfl (by decide)
  refine ⟨μ, paid, ?_⟩
  intro y hy
  have out := paid.all y hy
  obtain ⟨j, ptr, _, low, high, clean, _, next, _⟩ := out.tail
  refine ⟨out.ticks, ?_, ?_, j, ptr, low, high, clean, next⟩
  · rw [out.result.pc]
    exact (here Z).2
  · intro i lo hi
    rw [out.result.old i (by omega) hi]
    change (if i < 351 then shifted old i else 0) = old i
    rw [ite_eq_left hi, shifted, ite_eq_left lo]

#print axioms reserved
#print axioms shifted
#print axioms host
#print axioms spike
#print axioms signed_inputs
#print axioms raw
#print axioms here
#print axioms reserved_setup
#print axioms spiked
#print axioms exact_credit

end CVPRelease.RectEnvelope.Boundary
