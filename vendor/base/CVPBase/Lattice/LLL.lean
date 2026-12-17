/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import CVPBase.Lattice.IntegralPotential
public import CVPBase.Lattice.LLLFuel
public import CVPBase.Lattice.LLLStep
public import CVPBase.Lattice.LLLWidth
import Mathlib.Tactic.Linarith

/-!
# Exact rational LLL with a certified exchange budget

Reduce all columns, then scan the *new* basis and exchange the first
violating pair. The common denominator is fixed by the original input.
The proof uses positive integral potentials, the program only needs the
input height and cached Gram–Schmidt data. Only tables returned by
`gsCache` are used. Records assembled or edited by clients can carry the
same matrix index without satisfying the cache equations.

The counter measures adjacent exchanges. It does not account for
arithmetic, memory traffic or bit complexity on a RAM.
-/

@[expose] public section

namespace CVPBase

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)

/-- Check independence on the exact lengths of a fresh Gram–Schmidt table. -/
def independentColumns : Bool :=
  let c := gsCache A
  (List.finRange n).all fun i => decide (0 < c.lengths[i])

/-- Sound and complete even for zero columns or zero ambient dimension. -/
theorem independentColumns_iff :
    independentColumns A = true ↔ LinearIndependent ℚ A.col := by
  simp only [independentColumns, List.all_eq_true, List.mem_finRange, forall_const,
    decide_eq_true_eq, gsCache_length, linearIndependent_iff_gsLengthSq_pos]

/-- An LLL-reduced output represents the input lattice in the recorded coordinates. -/
structure LLLState.Reduced (s : LLLState m n) : Prop extends LLLState.Represents A s where
  /-- All earlier Gram–Schmidt coefficients have absolute value at most one half. -/
  sizeReduced : IsSizeReduced s.basis
  /-- All adjacent comparisons hold for the parameter three quarters. -/
  lovasz : LovaszCondition s.basis (3 / 4)

/-- The adjacent bound used in reduced-basis enumeration. -/
theorem LLLState.Reduced.adjacent {B : Matrix (Fin m) (Fin n) ℚ} {s : LLLState m n}
    (h : s.Reduced B) (i j : Fin n) (hij : j.val = i.val + 1) :
    gsLengthSq s.basis i ≤ 2 * gsLengthSq s.basis j :=
  h.sizeReduced.adjacent_three_quarters h.lovasz i j hij

/-- Each unit of fuel pays for one complete pass, including the final successful check. -/
def lllLoop : ℕ → LLLState m n → Option (LLLState m n)
  | 0, _ => none
  | k + 1, s =>
    let v := s.reduce
    match firstLovaszFailure v.basis with
    | none => some v
    | some (i, j) => lllLoop k (v.exchange i j)

/-- Exhaustion forces a large initial potential. On success the counter
records fewer exchanges than the supplied number of passes. -/
theorem lllLoop_spec (fuel : ℕ) (s : LLLState m n) (h : s.Represents A) :
    match lllLoop fuel s with
    | none => (4 / 3 : ℚ) ^ fuel ≤ lllPotential A.den s.basis
    | some r => r.Reduced A ∧ s.swaps ≤ r.swaps ∧ r.swaps < s.swaps + fuel := by
  induction fuel generalizing s with
  | zero =>
    have hp : ∃ t : ℕ, 0 < t ∧ lllPotential A.den s.basis = (t : ℚ) :=
      scaledPrefixProduct_nat A s.basis h.same.le h.independent
    obtain ⟨t, ht, he⟩ := hp
    simp only [lllLoop, pow_zero, he]
    exact_mod_cast ht
  | succ k ih =>
    rw [lllLoop]
    cases hs : firstLovaszFailure s.reduce.basis with
    | none =>
      refine ⟨⟨h.reduce, ?_, (firstLovaszFailure_eq_none_iff _).mp hs⟩, le_rfl, ?_⟩
      · change IsSizeReduced (lllReducePass s.basis).1
        rw [lllReducePass_basis]
        exact isSizeReduced_sizeReduce _
      · exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
    | some p =>
      obtain ⟨i, j⟩ := p
      obtain ⟨adj, bad, _⟩ := firstLovaszFailure_spec _ hs
      specialize ih (s.reduce.exchange i j) (h.reduce.exchange i j)
      dsimp only
      cases hr : lllLoop k (s.reduce.exchange i j) with
      | none =>
        rw [hr] at ih
        have hdrop := lllPotential_swap_lt A.den s.reduce.basis
          (Nat.pos_of_ne_zero A.den_ne_zero) h.reduce.independent adj bad
        have hp : lllPotential A.den s.reduce.basis = lllPotential A.den s.basis := by
          change lllPotential _ (lllReducePass _).1 = _
          rw [lllReducePass_basis, lllPotential_sizeReduce]
        rw [hp] at hdrop
        change (4 / 3 : ℚ) ^ k ≤ lllPotential A.den (swapColumns s.reduce.basis i j) at ih
        rw [pow_succ]
        linarith only [hdrop, ih]
      | some r =>
        rw [hr] at ih
        obtain ⟨hout, hlo, hhi⟩ := ih
        change s.swaps + 1 ≤ r.swaps at hlo
        change r.swaps < s.swaps + 1 + k at hhi
        exact ⟨hout, by omega, by omega⟩

/-- Exact LLL at parameter three quarters. Reject a dependent input.
The empty basis is accepted. -/
def lll : Option (LLLState m n) :=
  if independentColumns A then lllLoop (lllFuel A) (.initial A) else none

/-- Every independent input succeeds with a unimodular transformation,
a reduced basis of the same lattice and a strict exchange bound. -/
theorem lll_success (ha : LinearIndependent ℚ A.col) :
    ∃ r, lll A = some r ∧ r.Reduced A ∧ |r.change.det| = 1 ∧ r.swaps < lllFuel A := by
  have hs := lllLoop_spec A (lllFuel A) _ (LLLState.represents_initial ha)
  rw [lll, ite_eq_left ((independentColumns_iff A).mpr ha)]
  cases hr : lllLoop (lllFuel A) (.initial A) with
  | none =>
    rw [hr] at hs
    exact (not_le_of_gt (lllPotential_lt_fuel A) hs).elim
  | some r =>
    rw [hr] at hs
    obtain ⟨h, _, hlt⟩ := hs
    refine ⟨r, rfl, h, h.toRepresents.unimodular ha, ?_⟩
    simpa only [LLLState.initial, zero_add] using hlt

/-- The public entry fails exactly on dependent inputs. -/
theorem lll_eq_none_iff : lll A = none ↔ ¬LinearIndependent ℚ A.col := by
  constructor
  · intro h ha
    obtain ⟨_, hr, _⟩ := lll_success A ha
    rw [h] at hr
    contradiction
  · intro h
    rw [lll, ite_eq_right (mt (independentColumns_iff A).mp h)]

/-- Extract all guarantees directly from the actual return value. -/
theorem lll_spec {r : LLLState m n} (hr : lll A = some r) :
    LinearIndependent ℚ A.col ∧ r.Reduced A ∧ |r.change.det| = 1 ∧ r.swaps < lllFuel A := by
  have ha : LinearIndependent ℚ A.col := by
    by_contra h
    rw [(lll_eq_none_iff A).mpr h] at hr
    contradiction
  obtain ⟨s, hs, h⟩ := lll_success A ha
  rw [hr] at hs
  exact ⟨ha, Option.some.inj hs ▸ h⟩

/-- Only the input numerators and denominators enter this exchange bound.
The final successful pass is included in the right-hand side. -/
theorem lll_swaps_lt_of_size {r : LLLState m n} (hr : lll A = some r) (b : ℕ)
    (hnum : ∀ i j, (A i j).num.natAbs.size ≤ b)
    (hden : ∀ i j, (A i j).den.size ≤ b) :
    r.swaps < 3 * (((2 * b + 1) * (m * n + 1)) * n * n + 1) :=
  (lll_spec A hr).2.2.2.trans_le (lllFuel_le_of_size A b hnum hden)

/-- Successful replay determines the exact threshold independently of
the potential bound. Each nonterminal pass increments the counter once. -/
private theorem replay {s r : LLLState m n} {k : ℕ} (ret : lllLoop k s = some r) :
    s.swaps ≤ r.swaps ∧ ∀ f, lllLoop f s =
      if r.swaps < s.swaps + f then some r else none := by
  induction k generalizing s with
  | zero => simp [lllLoop] at ret
  | succ k ih =>
    cases hs : firstLovaszFailure s.reduce.basis with
    | none =>
      simp only [lllLoop, hs, Option.some.injEq] at ret
      subst r
      refine ⟨le_rfl, ?_⟩
      have count : s.reduce.swaps = s.swaps := rfl
      intro f
      cases f with
      | zero => simp [lllLoop, count]
      | succ f => simp [lllLoop, hs, count]
    | some p =>
      obtain ⟨i, j⟩ := p
      simp only [lllLoop, hs] at ret
      obtain ⟨hle, hr⟩ := ih (s := s.reduce.exchange i j) ret
      have count : (s.reduce.exchange i j).swaps = s.swaps + 1 := rfl
      rw [count] at hle
      refine ⟨by omega, ?_⟩
      intro f
      cases f with
      | zero => simp [lllLoop, show ¬ r.swaps < s.swaps by omega]
      | succ f =>
        simp only [lllLoop, hs, hr, count]
        rw [show s.swaps + 1 + f = s.swaps + (f + 1) by omega]

/-- The least successful fuel is exactly the reported exchange count
plus one. Too little fuel returns no partial basis, and all larger
budgets return the identical matrix, transformation and counter. -/
theorem lll_exact_fuel {r : LLLState m n} (h : lll A = some r) (f : ℕ) :
    lllLoop f (.initial A) = if r.swaps < f then some r else none := by
  have ha := (lll_spec A h).1
  rw [lll, ite_eq_left ((independentColumns_iff A).mpr ha)] at h
  simpa only [LLLState.initial, zero_add] using (replay h).2 f

end CVPBase
