import ExactCVP.ReleaseGreedyProbability

/-!
# Boundary cases and an executable rectangular example
-/

namespace CVPRelease.Greedy

open Spec (Basis Coeff)
open LinftySVP.Algorithm (Program)
open CVP.Parameters (Cost)
open CVPBase.Distance (squared)
open scoped ENNReal

variable {m n : ℕ}

/-- The empty basis is ready with certainty even for a completely arbitrary guest. -/
theorem empty_success (A : Basis m 0) (k : ℕ) (S : Program) (T : Cost) :
    (law A k S T).toOuterMeasure {s | Projector.Ready s.basis 0} = 1 := by
  rw [PMF.toOuterMeasure_apply_eq_one_iff]
  intro s _
  exact ⟨linearIndependent_empty_type, fun i => Fin.elim0 i, le_rfl⟩

/-- No calls are needed at zero repetitions. All deterministic pivots and
size passes still take place in a lawful monad. -/
theorem program_zero {M : Type → Type} [Monad M] [LawfulMonad M] (A : Basis m n)
    (call : ∀ r : ℕ, Basis m r → M (Option (Coeff r))) :
    program A 0 call = pure (replay A (fun _ => []) n) := by
  suffices ∀ j ≤ n, through A 0 call j = pure (replay A (fun _ => []) j) from this n le_rfl
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    let i : Fin n := ⟨j,hj⟩
    rw [through, dite_eq_left i.isLt, ih (Nat.le_of_lt hj), pure_bind, draw, map_pure,
      replay_succ A _ i]

theorem law_zero (A : Basis m n) (S : Program) (T : Cost) :
    law A 0 S T = PMF.pure (replay A (fun _ => []) n) :=
  program_zero A (decodedCall S T)

/-- Entire tapes of rejections and decoded zeros have exactly the same
effect as using the deterministic fallbacks at every cut. -/
theorem replay_no_candidates (A : Basis m n) (x : Tapes n)
    (bad : ∀ i z, some z ∈ x i → z = 0) (j : ℕ) :
    replay A x j = replay A (fun _ => []) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    by_cases hj : j < n
    · let i : Fin n := ⟨j,hj⟩
      rw [replay_succ A x i, replay_succ A _ i, ih]
      unfold advance
      rw [SVPBoost.no_candidates _ _ _ _ (bad i)]
      rfl
    · rw [replay, dite_eq_right hj, replay, dite_eq_right hj, ih]

/-- The last projected rank has a single column, so the last inequality
is exact even if all solver outputs are bad. -/
theorem last_minimum (A : Basis m n) (i : Fin n) (last : i.val+1 = n)
    (z : Coeff (n-i.val)) (hz : z ≠ 0) :
    Projector.squares A i ≤ squared (Projector.image A i.val) 0 z := by
  let a : Fin (n-i.val) := ⟨0, SVPBoost.remaining i.isLt⟩
  have expand : z = z a • SVPBoost.unit a := by
    funext b
    have e : b = a := Fin.ext (by change b.val = 0; omega)
    rw [e, Pi.smul_apply, SVPBoost.unit, ite_eq_left rfl, smul_eq_mul, mul_one]
  have ne : z a ≠ 0 := by
    intro eq
    exact hz (expand.trans (by rw [eq, zero_smul]))
  have le : (1 : ℚ) ≤ (z a : ℚ)^2 := by
    exact_mod_cast (sq_pos_of_ne_zero ne : 0 < (z a)^2)
  rw [← SVPBoost.projected_first, expand, FlagStep.score_smul]
  exact le_mul_of_one_le_left (FlagStep.score_nonneg _ _) le

theorem rank_one_success (A : Basis m 1) (k : ℕ) (S : Program) (T : Cost)
    (hA : LinearIndependent ℚ A.col) :
    (law A k S T).toOuterMeasure {s | Projector.Ready s.basis 1} = 1 := by
  rw [PMF.toOuterMeasure_apply_eq_one_iff]
  intro s h
  have best : Optimal s.basis := fun i => last_minimum _ i (by omega)
  exact best.ready (law_output A k S T hA h).represents.independent

namespace Boundary

open SVPBoost.Boundary (matrix)
open RationalChart

/-- Record the rank and the square of the first matrix entry, newest first.
Send opposite shortest replies at rank two and reject every rank-one call. -/
def probe (r : ℕ) (Q : Basis 3 r) :
    StateM (List (ℕ × ℚ)) (Option (Coeff r)) := fun log =>
  let a := if h : 0 < r then Q ⟨0,Nat.zero_lt_succ 2⟩ ⟨0,h⟩ else Exact.zero
  let z : Coeff r := fun j =>
    if log.isEmpty then (if j.val = 0 then -1 else 1) else (if j.val = 0 then 1 else -1)
  (if r = 2 then some z else none, (r, Exact.mul a a) :: log)

/-- Check call order, both adaptive projections, the stable tie and the
orientation of the accumulated integer change on the rectangular fixture.
The initial projection at cut one would have first entry zero. -/
theorem adaptive_tie :
    let result := (program matrix 2 probe).run []
    result.2 = [(1,16), (1,16), (2,16), (2,16)] ∧
      result.1.change 0 0 = -1 ∧ result.1.change 1 0 = 1 ∧
      result.1.basis 1 0 = 1/2 ∧ result.1.basis 1 1 = 0 ∧
      Projector.image matrix 1 0 0 = 0 := by
  decide +kernel

/-- A nonprimitive, suboptimal reply beats the unit fallback. C5 strips
its factor of two before the coefficient map and size pass are applied. -/
theorem nonprimitive :
    let ys : SVPBoost.Tape 2 := [none, some (fun _ => 0), some (fun j =>
      if j.val = 0 then -2 else 2), some (fun _ => 37)]
    let s := advance (Tiny.start matrix) 0 ys
    List.ofFn (SVPBoost.greedy matrix 0 tie ys) = [-2, 2] ∧
      s.change 0 0 = -1 ∧ s.change 1 0 = 1 ∧ Projector.squares s.basis 0 = 1/4 := by
  decide +kernel

open LinftySVP.Algorithm (execute init loadBits)
open Decode.Boundary (guest writer write_run)

/-- The test guest writes an empty header and halts. -/
def reject : Program := guest [0]

theorem reject_kernel (bs : List Bool) (pos : 0 < n) :
    Decode.kernel reject bs 1 n = PMF.pure none := by
  have pl : Guest.Placed reject (init (loadBits bs)).pc (writer 0 [0]) := by
    intro i _
    change (writer 0 [0])[0+i]? = _
    rw [zero_add]
  obtain ⟨t, path, _, data, _⟩ := write_run rfl pl
  have eq : execute reject bs (1+1) = PMF.pure t := path
  have head : t.mem 0 = 0 := data 0 (by decide)
  rw [Decode.kernel, eq, PMF.pure_map]
  apply congrArg PMF.pure
  rw [Decode.reply_none_iff pos]
  rintro ⟨fs, stored, fit, _⟩
  have yes := Decode.marked_iff.mpr ⟨_, stored, fit⟩
  rw [Decode.marked, decide_eq_true_eq, head] at yes
  exact lt_irrefl _ yes.1

/-- This actual guest always forces fallback, for any repetition count. -/
theorem reject_output (A : Basis m n) (k : ℕ) {s : CVPBase.LLLState m n}
    (hs : s ∈ (law A k reject (fun _ _ => 1)).support) :
    s = replay A (fun _ => []) n := by
  obtain ⟨x, hx, rfl⟩ := (mem_law_iff _ _ _ _ _).mp hs
  apply replay_no_candidates
  intro i z hz
  have mem := (tape_support A x i k reject (fun _ _ => 1) hx).2 (some z) hz
  rw [decodedCall, reject_kernel _ (SVPBoost.remaining i.isLt), PMF.mem_support_pure_iff] at mem
  contradiction

/-- On this input all failures preserve the lattice and size reduction,
while the first projected inequality genuinely fails. -/
theorem failure_mass (k : ℕ) :
    (law matrix k reject (fun _ _ => 1)).toOuterMeasure
      {s | Output matrix s ∧ ¬ Projector.Ready s.basis 2} = 1 := by
  rw [PMF.toOuterMeasure_apply_eq_one_iff]
  intro s hs
  rw [reject_output matrix k hs]
  refine ⟨replay_output _ _ SVPBoost.Boundary.independent, ?_⟩
  intro ready
  have yes := SVPBoost.test_accepts _ 0 tie [] (ready.reduced 0)
  have no : SVPBoost.test (replay matrix (fun _ => []) 2).basis 0 tie [] = false := by
    decide +kernel
  exact Bool.false_ne_true (no.symm.trans yes)

end Boundary

#print axioms empty_success
#print axioms program_zero
#print axioms law_zero
#print axioms replay_no_candidates
#print axioms last_minimum
#print axioms rank_one_success
#print axioms Boundary.probe
#print axioms Boundary.adaptive_tie
#print axioms Boundary.nonprimitive
#print axioms Boundary.reject
#print axioms Boundary.reject_kernel
#print axioms Boundary.reject_output
#print axioms Boundary.failure_mass

end CVPRelease.Greedy
