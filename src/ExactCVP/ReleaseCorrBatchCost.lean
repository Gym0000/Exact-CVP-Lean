import ExactCVP.ReleaseCorrBatchOccurrence

/-! # Magnitude widths and per-path log cost -/

namespace CVPRelease.CorrBatch

open LinftySVP.Algorithm (Program State run bits)
open Spec (Coeff)

variable {m n p q k b : ℕ} {d : Params m n} {P : Program} {s z : State}
    {xs us : List (Coeff n)}

/-- The width chosen by the entry point is exactly the least common
bound on input coordinate widths. It excludes the previous current
point, the scratch arrays, old destination words and all other memory. -/
theorem inputWidth_le :
    inputWidth xs us ≤ b ↔
      (∀ x ∈ xs, ∀ i, bits (x i) ≤ b) ∧ ∀ x ∈ us, ∀ i, bits (x i) ≤ b := by
  constructor
  · exact fun le => ⟨fun _ hx i => (root_bits hx us i).trans le,
      fun _ hx i => (move_bits xs hx i).trans le⟩
  · rintro ⟨hx, hu⟩
    refine Correction.coeff_le (fun _ => Nat.zero_le _) ?_
    intro x h
    exact (List.mem_append.mp h).elim (hx x) (hu x)

/-- This quadratic price operates on bit lengths. In particular the
prior high-water address and runtime row count enter only through size. -/
theorem Params.unit_eq (d : Params m n) :
    let A := (max d.cells (d.entry+173)).size
    let W := max d.N.size (d.v+(2*d.cap+1).size)
    d.unit = 1 + 3*A + (W+A+2+1)^2 := rfl

/-- For nonempty coordinates the real end cursor already bounds N.
For zero coordinates the count still has its own logarithmic allowance. -/
theorem Execution.count_width (r : Execution d P p q xs s z k) (pos : 0 < n) :
    d.N.size ≤ d.cells.size := by
  have le := Nat.le_mul_of_pos_right xs.length pos
  have bound := r.buffers.inputEnd
  have := r.start.lower
  have hi : d.cp+n ≤ d.cells := d.window_end
  apply Nat.size_le_size
  rw [← r.length]
  omega

/-- Concrete instruction and elapsed-time bounds on the host. The caller
price is charged at the single fixed call PC. Two signed copies plus
the two jumps are charged at the library unit price. -/
theorem Execution.cost (r : Execution d P p q xs s z k) :
    k ≤ 7 + d.N*(d.callSteps + (16*n+22)) ∧
    z.time ≤ s.time + (7*d.unit + d.N*(d.callTime + (16*n+22)*d.unit)) ∧
    ∀ j ≤ k, ∀ y ∈ (run P j s).support,
      y.time ≤ s.time + (d.N+1)*(d.callTime + (16*n+22)*d.unit) := by
  exact ⟨r.steps.trans_eq d.cost_eq.1, r.time.trans_eq (congrArg (s.time + ·) d.cost_eq.2),
    fun _ le _ hy => (r.during le hy).2.2.1.trans (Nat.add_le_add_left d.linear _)⟩

/-- The whole machine image uses only deterministic public instructions. -/
theorem program_clean (e : ℕ) : (program e).all Pilot.Relay.oldClean = true := by
  simp only [program, loop, body, List.all_append, Correction.caller_clean]
  rfl

end CVPRelease.CorrBatch
#print axioms CVPRelease.CorrBatch.inputWidth_le
#print axioms CVPRelease.CorrBatch.Params.unit_eq
#print axioms CVPRelease.CorrBatch.Execution.cost
#print axioms CVPRelease.CorrBatch.program_clean
