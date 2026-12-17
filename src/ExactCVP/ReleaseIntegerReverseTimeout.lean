import ExactCVP.ReleaseIntegerReverseScan

/-!
# Detecting and measuring exhaustion on the actual tape

Testing the final attempted slot distinguishes acceptance of the mode from
a timeout. The joint law of all potential outcomes gives the exact mass
of the failure event without evaluating any skipped slot in the reader.
-/

namespace CVPRelease.IntegerReverse

open GDD.Sampling
open Scalar (Tape)
open ScalarBounds (ratBits tapeBound attempts indexBits coinBits count lower radius nearest)

variable {b w p : ℕ} {q : ℚ}

/-- Inspect only the last attempted pair, with a total default for invalid parameters. -/
def timedOut (p : ℕ) (q a : ℚ) (x : Tape b) : Bool :=
  let j := trials p q a x - 1
  if hj : j < attempts p then (attemptAt p q a x ⟨j, hj⟩).isNone else false

theorem timedOut_iff (hq : 0 < q) (p : ℕ) (a : ℚ) (x : Tape b) :
    timedOut p q a x = true ↔ ∀ j, attemptAt p q a x j = none := by
  rcases stopped hq p a x with ⟨j, _, ha, he⟩ | ⟨hf, he⟩
  · change trials p q a x = j.val + 1 at he
    change attemptAt p q a x j = some (draw p q a x) at ha
    have hn : ¬ ∀ l, attemptAt p q a x l = none := fun h => by rw [h] at ha; contradiction
    simp only [timedOut, he, Nat.add_sub_cancel, dite_eq_left j.isLt, Fin.eta, ha]
    simp [hn]
  · rw [Prod.mk.injEq] at he
    have hlt := Nat.sub_lt (ScalarBounds.attempts_pos p) (by decide : 0 < 1)
    simp only [timedOut, he.1, dite_eq_left hlt, hf, Option.isNone_none, implies_true]

theorem timeout_result (hq : 0 < q) (a : ℚ) (x : Tape b) (ht : timedOut p q a x = true) :
    trials p q a x = attempts p ∧ draw p q a x = (ScalarDomain.shifted a).mode := by
  have he := run_timeout hq a x ((timedOut_iff hq p a x).mp ht)
  rwa [run_pair, ScalarBounds.nearest_eq, Prod.mk.injEq] at he

theorem accepted_result (hq : 0 < q) (a : ℚ) (x : Tape b) (ht : timedOut p q a x = false) :
    ∃ j : Fin (attempts p), (∀ l, l < j → attemptAt p q a x l = none) ∧
      attemptAt p q a x j = some (draw p q a x) ∧ trials p q a x = j.val + 1 := by
  apply (stopped hq p a x).resolve_right
  exact fun h => Bool.false_ne_true (ht.symm.trans ((timedOut_iff hq p a x).mpr h.1))

private noncomputable def wordLaw (s h n : ℕ) (v : ℕ → ℤ) (t : ℤ → ℕ) :=
  (scalarAttemptRoll s h).map (testWords n v t)

private theorem wordLaw_eq (hq : 0 < q) (a : ℚ) (p : ℕ) :
    wordLaw (indexBits q a p) (coinBits p) (count q a p)
      (fun i => lower a (radius q p) + i) (IntegerSampler.ticket q a (coinBits p)) =
      attemptLaw q a (1 / 2 ^ p) := by
  rw [ScalarBounds.indexBits_eq hq, ← ScalarBounds.scalarBudgetCoinBits_eq,
    ScalarBounds.count_eq hq, ← value_eq hq]
  rfl

private theorem block_law {n s h : ℕ} (fit : n * (s + h) ≤ b)
    (size : ℕ) (v : ℕ → ℤ) (t : ℤ → ℕ) :
    (Draw.uniform (Tape b)).map (fun x => List.ofFn fun j : Fin n =>
      testWords size v t (Scalar.unpack s h (Scalar.chunk (takeBits (n * (s + h)) x) j))) =
      GDD.Prob.iidList (wordLaw s h size v t) n := by
  let f : Tape (s + h) → Option ℤ := testWords size v t ∘ Scalar.unpack s h
  have he : (Draw.uniform (Tape (s + h))).map f = wordLaw s h size v t := by
    rw [wordLaw, ← Scalar.unpack_law, PMF.map_comp]
  have h := congrArg (PMF.map (Scalar.blocks f n)) (Reverse.takeBits_law fit)
  rw [PMF.map_comp, Scalar.blocks_law, he] at h
  exact h

/-- Potential outcomes of every slot of this chunk, including the unused tail. -/
theorem outcomes_law (hq : 0 < q) (hw : ratBits q ≤ w) (hp : 1 ≤ p) (a : ℚ) :
    (Draw.uniform (Tape (tapeBound w p))).map (fun x => List.ofFn (attemptAt p q a x)) =
      GDD.Prob.iidList (attemptLaw q a (1 / 2 ^ p)) (attempts p) := by
  rw [← wordLaw_eq hq]
  exact block_law (n := attempts p) (s := indexBits q a p) (h := coinBits p)
    (ScalarBounds.tapeBits_le a hq hw hp) _ _ _

private theorem list_none_iff {n : ℕ} (f : Fin n → Option ℤ) :
    List.ofFn f = List.replicate n none ↔ ∀ j, f j = none := by
  rw [← List.ofFn_const]
  exact List.ofFn_injective.eq_iff.trans funext_iff

/-- Exact probability of the timeout flag on a padded uniform chunk. -/
theorem timeout_probability (hq : 0 < q) (hw : ratBits q ≤ w) (hp : 1 ≤ p) (a : ℚ) :
    GDD.Prob.eventProb (Draw.uniform (Tape (tapeBound w p))) {x | timedOut p q a x = true} =
      (attemptLaw q a (1 / 2 ^ p) none).toReal ^ attempts p := by
  let f := fun x : Tape (tapeBound w p) => List.ofFn (attemptAt p q a x)
  have he : {x : Tape (tapeBound w p) | timedOut p q a x = true} =
      f ⁻¹' {List.replicate (attempts p) none} := by
    ext x
    exact (timedOut_iff hq p a x).trans (list_none_iff _).symm
  rw [he, ← GDD.Prob.eventProb_map, show (Draw.uniform _).map f = _ from outcomes_law hq hw hp a]
  simp [GDD.Prob.iidList_apply_toReal]

theorem chunk_timeout_le (hq : 0 < q) (hw : ratBits q ≤ w) (hp : 1 ≤ p) (a : ℚ) :
    GDD.Prob.eventProb (Draw.uniform (Tape (tapeBound w p))) {x | timedOut p q a x = true} ≤
      1 / (2 : ℝ) ^ (p + 1) := by
  rw [timeout_probability hq hw hp, ← ScalarBounds.scalarBudgetJ_dyadic]
  refine (timeout_le hq (ScalarBounds.dyadic_pos p) a).trans_eq ?_
  push_cast
  rw [pow_succ, div_div]

#print axioms timedOut_iff
#print axioms timeout_result
#print axioms accepted_result
#print axioms wordLaw
#print axioms wordLaw_eq
#print axioms block_law
#print axioms outcomes_law
#print axioms list_none_iff
#print axioms chunk_timeout_le

end CVPRelease.IntegerReverse
