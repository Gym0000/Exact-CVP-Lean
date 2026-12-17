import ExactCVP.ReleaseDecodeCall

/-!
# The solver guarantee at physical return

The success event identifies the original coefficient tuple of the
same guest sample. It also implies the event observable at the caller.
-/

namespace CVPRelease.Decode

open Guest CVPRelease.Flow Simulation
open LinftySVP.Algorithm (Program Memory State bits)
open Spec (Basis Coeff Shortest Stores answer svpBits)
open scoped ENNReal

variable {H G : Program} {s : State} {F p out d m n T : ℕ}
  {A : Basis m n} {ν : PMF (Exit Mark)} {ρ : ℝ}

/-- The tuple is still in column order. Its coordinate widths satisfy the
sharper bound for genuine shortest solutions. -/
def Written (A : Basis m n) (d : ℕ) (v : Memory) (z : Coeff n) : Prop :=
  v 2 = 1 ∧ v 9 = 1 ∧ v 11 = ↑n ∧ v 7 = ↑(d+n) ∧
    RSA.RAM.Lib.WordsAt v d (List.ofFn z) ∧
    ∀ i : Fin n, v (d+i.val) = z i ∧ 2 * bits (v (d+i.val)) + 2 ≤ (svpBits A).length

/-- The same sample, including the exact successful guest spelling. -/
def Success (A : Basis m n) (d : ℕ) (y : Exit Mark) : Prop :=
  ∃ z, Stores y.value.guest.mem (Spec.answer z) ∧ Shortest A z ∧ Written A d y.state.mem z

theorem Run.shortest (r : Run H G F p out d n s (svpBits A) T ν)
    (ha : LinearIndependent ℚ A.col) {y : Exit Mark} (hy : y ∈ ν.support)
    {z : Coeff n} (stored : Stores y.value.guest.mem (Spec.answer z)) (best : Shortest A z) :
    Written A d y.state.mem z := by
  obtain ⟨ok, flag, count, stop, table, same⟩ :=
    r.answer hy stored (ShortBits.shortest_answer_length A ha best)
  refine ⟨ok, flag, count, stop, table, fun i => ⟨same i, ?_⟩⟩
  rw [same]
  exact ShortBits.shortest_field_le A ha best i

theorem Run.success (r : Run H G F p out d n s (svpBits A) T ν)
    (ha : LinearIndependent ℚ A.col)
    (sol : Spec.Trial G (svpBits A) T (fun _ => True)
      (fun g => ∃ z, Stores g (Spec.answer z) ∧ Shortest A z)) :
    (2 : ℝ≥0∞)/3 ≤ ν.toOuterMeasure {y | Success A d y} := by
  have prob := sol.2
  rw [← r.exactLaw, PMF.toOuterMeasure_map_apply] at prob
  apply prob.trans
  apply ν.toOuterMeasure_mono
  rintro y ⟨⟨z, stored, best⟩, hy⟩
  exact ⟨z, stored, best, r.shortest ha hy stored best⟩

/-- A direct interface at a specified observation bound. -/
theorem svp_trial (ha : LinearIndependent ℚ A.col)
    (sol : Spec.Trial G (svpBits A) T (fun _ => True)
      (fun g => ∃ z, Stores g (Spec.answer z) ∧ Shortest A z))
    (pl : Placed H s.pc (code s.pc G)) (st : Start F p out d n s (svpBits A)) :
    ∃ ν, Run H G F p out d n s (svpBits A) T ν ∧
      (2 : ℝ≥0∞)/3 ≤ ν.toOuterMeasure {y | Success A d y} := by
  obtain ⟨ν, r⟩ := call pl st sol
  exact ⟨ν, r, r.success ha sol⟩

/-- The requested layout in terms of the original vector-call interface.
The input already pays for the expected rank by linear independence. -/
theorem svp (hs : Spec.ExactSVP G ρ) :
    ∃ τ, CVP.Parameters.HasRate τ ρ ∧
      ∀ (m n : ℕ) (A : Basis m n), 0 < n → LinearIndependent ℚ A.col →
      ∀ (H : Program) (s : State) (F p out d : ℕ),
        Placed H s.pc (code s.pc G) → VectorCall.Start F p out s (svpBits A) →
        258 ≤ p → s.mem 12 = ↑n → s.mem 13 = ↑d →
        out + 1 + (svpBits A).length^2 ≤ d → d + (svpBits A).length^2 ≤ F →
        ∃ ν, Run H G F p out d n s (svpBits A) (τ n (svpBits A).length) ν ∧
          (2 : ℝ≥0∞)/3 ≤ ν.toOuterMeasure {y | Success A d y} ∧
          (2 : ℝ≥0∞)/3 ≤ ν.toOuterMeasure {y | y.state.mem 2 = 1 ∧
            ∃ z, Shortest A z ∧ ∀ i : Fin n, y.state.mem (d+i.val) = z i} := by
  obtain ⟨τ, rate, solve⟩ := hs
  refine ⟨τ, rate, ?_⟩
  intro m n A hn ha H s F p out d pl vector lo rank dst sep room
  have length := ShortBits.rank_cost A ha
  rw [← ShortBits.cap_eq] at sep room
  have st : Start F p out d n s (svpBits A) :=
    ⟨vector, lo, hn, by omega, rank, dst, sep, room⟩
  obtain ⟨ν, r, success⟩ := svp_trial ha (solve m n A hn ha) pl st
  refine ⟨ν, r, success, success.trans (ν.toOuterMeasure_mono ?_)⟩
  rintro y ⟨⟨z, _, best, ok, _, _, _, _, cells⟩, _⟩
  exact ⟨ok, z, best, fun i => (cells i).1⟩

#print axioms Run.shortest
#print axioms Run.success
#print axioms svp_trial
#print axioms svp

end CVPRelease.Decode
