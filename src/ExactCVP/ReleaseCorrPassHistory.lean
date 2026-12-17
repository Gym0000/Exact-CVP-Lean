import ExactCVP.ReleaseCorrPassVisit

/-! # Elapsed time along the actual chronological visit history -/

namespace CVPRelease.CorrPass

open LinftySVP.Algorithm (Program State bits)
open LinftySVP.Algorithm.Structured (testState)
open Spec (Coeff)
open CorrBatch (Params History)
open Correction (count)

variable {m n g b A a q k i : ℕ} {d : Params m n} {R : List (Coeff n)}
  {P : Program} {s z : State}

/-- All copies and jumps in a visit, and a single resident scan budget. -/
def visitSteps (d : Params m n) := d.callSteps + (16*n+22)
def batchSteps (d : Params m n) := 7 + d.N*visitSteps d

namespace Bounds

variable (h : Bounds d g b A)
include h

theorem jump_one {target : ℕ} (pos : target ≤ d.limit) (one : s.mem 103 = 1) :
    (testState 103 target s).time ≤ s.time + price m n g b A := by
  apply h.jump_time pos (by unfold Params.limit; omega)
  rw [one]
  exact (Nat.size_le_size (show 1 ≤ 2*d.cap+1 by omega)).trans h.displacement

theorem history_time (spill : d.base+count d.us+9 < d.l.coeff)
    (hist : History d P a q i R s z k) (len : R.length ≤ d.N)
    (roots : ∀ x ∈ R, ∀ j, bits (x j) ≤ b) :
    z.time ≤ s.time + (R.length * visitSteps d + 2)*price m n g b A := by
  have limit : d.site ≤ d.limit := by unfold Params.site Params.limit; omega
  induction hist with
  | @nil _ _ _ s z cur _ stop =>
    subst z
    have first := h.jump_time (s := s) (reg := 104) limit (by unfold Params.limit; omega)
      (by rw [cur.left]; exact Nat.zero_le _)
    have last := h.jump_one (s := testState 104 d.site s) le_rfl cur.one
    rw [List.length_nil, Nat.zero_mul, Nat.zero_add, two_mul]
    omega
  | @cons _ _ _ _ _ x xs s y z _ visit _ _ ih =>
    rw [List.length_cons] at len
    have left : s.mem 104 = ↑(xs.length+1) := visit.before.left
    have first := h.jump_time (s := s) (reg := 104) limit (by unfold Params.limit; omega)
      (by rw [left]; exact (Nat.size_le_size len).trans h.countBits)
    have mid := h.visit_time spill (roots x List.mem_cons_self) visit
    have back := h.jump_one (s := y) (target := d.entry+5)
      (by unfold Params.limit; omega) visit.after.one
    have tail := ih (by omega) (fun u hu => roots u (List.mem_cons_of_mem _ hu))
    rw [List.length_cons, Nat.succ_mul xs.length, show xs.length*visitSteps d + visitSteps d + 2 =
        xs.length*visitSteps d + 2 + (d.callSteps+(16*n+20)) + 2 by unfold visitSteps; omega,
      Nat.add_mul, Nat.add_mul, two_mul]
    omega

/-- The extra seven instructions are the five initial assignments and two
exit tests. There is no charge for a fictitious call when the list is empty. -/
theorem batch_time (r : CorrBatch.Execution d P a q R s z k)
    (roots : ∀ x ∈ R, ∀ j, bits (x j) ≤ b) :
    z.time ≤ s.time + batchSteps d * price m n g b A := by
  obtain ⟨_, u, _, _, init, loop⟩ := r.parts
  have start := init.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ h.copy_unit) _)
  have tail := h.history_time r.start.spill loop.visits r.length.le roots
  rw [r.length] at tail
  rw [show batchSteps d = 5+(d.N*visitSteps d+2) by unfold batchSteps; omega,
    Nat.add_mul, Nat.mul_comm 5]
  omega

end Bounds

#print axioms Bounds.history_time
#print axioms Bounds.batch_time

end CVPRelease.CorrPass
