import ExactCVP.ReleaseCorrPassWidths

/-! # The uniform inequality with each of the three lengths factored once -/

namespace CVPRelease.CorrPass

open LinftySVP.Algorithm (Program State run space)
open Spec (Basis Coeff)
open Correction (count)
open CorrInit (Config)

variable {m n g b k a q j : ℕ} {p : Config} {B : Basis m n}
  {t : Fin m → ℚ} {us R : List (Coeff n)} {P : Program} {s y v z w : State}

def work (m n : ℕ) := 35*n + m*(9*n+16) + 182

/-- All five variables of this polynomial are dimensions or bit lengths. -/
def poly (m n g b A : ℕ) := work m n * price m n g b A

theorem poly_eq (m n g b A : ℕ) :
    let W := 16*(A+1) + 3*(g+(1+m*(g+(1+n*g))) + (b+A) + 2)
    poly m n g b A = (35*n+m*(9*n+16)+182) * (16+3*W+(W+1)^2) := rfl

/-- The scan allowance includes the implicit zero move. The additive
term pays for all of preparation and the seven batch control steps. -/
theorem factor_steps (m n K rows cap : ℕ) :
    16*n+104 + (7+rows*(Correction.scans m n (K+1) cap + 12 + (16*n+22))) ≤
      (rows+1)*(K+1)*(cap+1)*work m n := by
  let H := 12*n + m*(9*n+16) + 26
  let C := (K+1)*(cap+1)
  have hc : 0 < C := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have p : 16*n+111 ≤ C*work m n :=
    (show 16*n+111 ≤ work m n by unfold work; omega).trans (Nat.le_mul_of_pos_left _ hc)
  have L : (K+1)*H + 7*n + 45 ≤ (K+1)*work m n := by
    calc
      _ ≤ (K+1)*H + (K+1)*(7*n+45) := by
        rw [Nat.add_assoc]
        exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) _
      _ ≤ _ := by
        rw [← Nat.mul_add]
        apply Nat.mul_le_mul_left
        unfold work H
        omega
  have visit : Correction.scans m n (K+1) cap + 12 + (16*n+22) ≤ C*work m n := by
    rw [show C*work m n = cap*((K+1)*work m n) + (K+1)*work m n by unfold C; ring]
    have tail : 16*n+41 ≤ (K+1)*work m n :=
      (show 16*n+41 ≤ work m n by unfold work; omega).trans
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have step := Nat.add_le_add (Nat.mul_le_mul_left cap L) tail
    unfold H at step
    unfold Correction.scans
    omega
  rw [show (rows+1)*(K+1)*(cap+1)*work m n = C*work m n + rows*(C*work m n) by
    unfold C; ring]
  exact (by rw [← Nat.add_assoc]; exact Nat.add_le_add p (Nat.mul_le_mul_left rows visit))

def budget (p : Config) (B : Basis m n) (t : Fin m → ℚ) (us R : List (Coeff n))
    (e : ℕ) :=
  (R.length+1)*(us.length+1)*(p.cap+1) *
    poly m n (Spec.cvpBits B t).length (CorrBatch.inputWidth R us) (pointerBits p m n R.length e)

namespace Execution

variable (r : Execution p B t us R a q P s y v z k)
include r

theorem steps : prepTicks n+k ≤ (R.length+1)*(us.length+1)*(p.cap+1)*work m n := by
  rw [prep_ticks]
  exact (Nat.add_le_add_left r.cost.2.1 _).trans (factor_steps ..)

/-- Charge the two parts individually at a common price. This also exposes
the tighter batch allowance, with no scan when there are zero roots. -/
theorem separate (words : Correction.Words B t g) (coords : CorrBatch.inputWidth R us ≤ b) :
    let U := price m n g b (pointerBits p m n R.length s.pc)
    v.time ≤ s.time + (16*n+104)*U ∧
    z.time ≤ v.time + (7 + R.length *
      (Correction.scans m n (us.length+1) p.cap + 12 + (16*n+22)))*U := by
  intro U
  have h := bounds_of_widths r.entry.raw.space s.pc words coords
  refine ⟨r.cost.1.trans (Nat.add_le_add_left ?_ _),
    h.batch_time r.batch (CorrBatch.inputWidth_le.mp coords).1⟩
  rw [prepTime, Nat.mul_comm (16*n+104)]
  apply Nat.mul_le_mul_right
  exact unit_le (W := R.length.size) (prep_width p m n R.length s.pc) (by unfold pointerBits; omega)

/-- There is no dependence on the old clocks, old coordinates, destination
contents or any other old scratch in the elapsed-time allowance. -/
theorem uniform_time (words : Correction.Words B t g) (coords : CorrBatch.inputWidth R us ≤ b) :
    z.time ≤ s.time + (R.length+1)*(us.length+1)*(p.cap+1) *
      poly m n g b (pointerBits p m n R.length s.pc) := by
  obtain ⟨first, last⟩ := r.separate words coords
  refine last.trans ((Nat.add_le_add_right first _).trans ?_)
  rw [Nat.add_assoc, ← Nat.add_mul, poly, ← Nat.mul_assoc]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (factor_steps ..)) _

theorem paid : z.time ≤ s.time + budget p B t us R s.pc :=
  r.uniform_time (Correction.wire_words ..) le_rfl

theorem during (le : j ≤ prepTicks n+k) (hw : w ∈ (run P j s).support) :
    w.halted = false ∧ s.time ≤ w.time ∧ w.time ≤ z.time ∧
    w.time ≤ s.time + budget p B t us R s.pc ∧
    w.peak ≤ max s.peak (space s.mem) + 2*budget p B t us R s.pc := by
  obtain ⟨u, hu, rest⟩ := LinftySVP.Algorithm.run_support_extend P s w le hw
  rw [r.law, PMF.mem_support_pure_iff] at hu
  subst u
  obtain ⟨time, peak⟩ := FasterSVP.RAM.run_mono P _ w z rest
  have pay := r.paid
  have top := r.peak
  refine ⟨?_, (FasterSVP.RAM.run_mono P _ s w hw).1, time, time.trans pay, by omega⟩
  cases stop : w.halted with
  | false => rfl
  | true =>
    rw [LinftySVP.Algorithm.run_halted P _ _ stop, PMF.mem_support_pure_iff] at rest
    have := r.live
    rw [rest, stop] at this
    contradiction

end Execution

#print axioms factor_steps
#print axioms Execution.separate
#print axioms Execution.uniform_time
#print axioms Execution.paid
#print axioms Execution.during

end CVPRelease.CorrPass
