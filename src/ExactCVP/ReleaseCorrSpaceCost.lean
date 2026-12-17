import ExactCVP.ReleaseCorrSpaceRun

/-! # Elapsed time in input bit lengths

The address estimate eliminates even the computed frontier from the
price. R occurs only via its bit length, including for zero columns.
-/

namespace CVPRelease.CorrSpace

open LinftySVP.Algorithm (Program State bits run)
open Spec (Basis Coeff)
open CVP.ResidentPack (coeffWidth)
open CorrInit (charge fee)

variable {m n K R pc g v : ℕ} {p : Plan} {P : Program} {s z y : State}
  {B : Basis m n} {t : Fin m → ℚ} {us roots : List (Coeff n)}

private theorem add_size (a b : ℕ) : (a+b).size ≤ a.size + b.size + 1 := by
  apply Nat.size_le.mpr
  have ha : a < 2^(a.size + b.size) := Nat.size_le.mp (Nat.le_add_right ..)
  have hb : b < 2^(a.size + b.size) := Nat.size_le.mp (Nat.le_add_left ..)
  rw [pow_succ]
  omega

private theorem mul_size (a b : ℕ) : (a*b).size ≤ a.size + b.size := by
  apply Nat.size_le.mpr
  rw [pow_add]
  exact (Nat.mul_le_mul_right _ (Nat.lt_size_self a).le).trans_lt
    (Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self b) (Nat.two_pow_pos _))

/-- The arithmetic on the raw register values needs only these bits.
The seven bits for the program length are included in the constant. -/
def addressBudget (p : Plan) (m n K R pc : ℕ) :=
  pc.size + p.free.size + R.size + 2*m.size + 6*n.size + 3*K.size + 17

theorem address_le (p : Plan) (m n K R pc : ℕ) :
    (max (p.stop m n K R) (pc + (LinftySVP.Layered.Main.lowered spaceText).size)).size ≤
      addressBudget p m n K R pc := by
  have b : (p.base n R).size ≤ p.free.size + R.size + n.size + 1 := by
    have := add_size p.free (R*n)
    have := mul_size R n
    unfold Plan.base
    omega
  have c : (p.current n K R).size ≤ (p.base n R).size + 2*K.size + n.size + 11 := by
    have := add_size K 1
    have := add_size (p.base n R) (K+1)
    have := add_size (p.base n R + (K+1)) 10
    have := mul_size (K+1) n
    have := add_size (p.base n R + (K+1) + 10) ((K+1)*n)
    have : (10 : ℕ).size = 4 := rfl
    have : (1 : ℕ).size = 1 := rfl
    unfold Plan.current
    omega
  have x : (p.x n K R).size ≤ (p.current n K R).size + n.size + 1 := add_size ..
  have tar : (p.y m n K R).size ≤ (p.x n K R).size + (m*n).size + 1 := add_size ..
  have gap : (p.gap m n K R).size ≤ (p.y m n K R).size + m.size + 1 := add_size ..
  have tab : (p.table m n K R).size ≤ (p.gap m n K R).size + n.size + 1 := add_size ..
  have limit : (p.stop m n K R).size ≤ (p.table m n K R).size + (K*n).size + 1 := add_size ..
  have := mul_size m n
  have := mul_size K n
  have := add_size pc 66
  have : (66 : ℕ).size = 7 := rfl
  rw [size]
  unfold addressBudget
  rcases le_total (p.stop m n K R) (pc+66) with le | le
  · rw [max_eq_right le]
    omega
  · rw [max_eq_left le]
    omega

/-- A polynomial for one unit of the K+1 allowance. A and W are bit
lengths. The step factor includes all 45 fixed instructions on the path. -/
def polynomial (m n A W : ℕ) :=
  (1 + 3*A + (W+A+3)^2) * (45 + 8*(m*n + m + n))

def budget (p : Plan) (m n K R pc g v : ℕ) :=
  polynomial m n (addressBudget p m n K R pc)
    (Correction.clearedBits m n g + v + p.cap.size + R.size) * (K+1)

theorem ticks_le (m n K : ℕ) :
    ticks m n K ≤ (45 + 8*(m*n + m + n)) * (K+1) := by
  rw [ticks_eq]
  have eq : (45 + 8*(m*n + m + n)) * (K+1) =
      45 + 8*(m*n + m + K*n) + (45*K + 8*K*(m*n + m) + 8*n) := by ring
  rw [eq]
  exact Nat.le_add_right ..

theorem charge_le (p : Plan) (R pc : ℕ) (hg : Correction.Words B t g)
    (hv : ∀ x ∈ us, ∀ i, bits (x i) ≤ v) :
    charge (window p B t us R) spaceText pc (ticks m n us.length) ≤
      budget p m n us.length R pc g v := by
  have payloadBound : payload B t us ≤ Correction.clearedBits m n g + v :=
    Nat.add_le_add hg.cleared (Correction.coeff_le (fun _ => Nat.zero_le _) hv)
  have width : (window p B t us R).width ≤
      Correction.clearedBits m n g + v + p.cap.size + R.size :=
    Nat.add_le_add_right (Nat.add_le_add_right payloadBound _) _
  unfold charge
  refine (CorrInit.fee_mono (address_le p m n us.length R pc) _ _).trans ?_
  unfold fee budget polynomial
  rw [Nat.mul_assoc (1 + _ + _)]
  exact Nat.mul_le_mul
    (Nat.add_le_add_left (Nat.pow_le_pow_left (Nat.add_le_add_right
      (Nat.add_le_add_right width _) _) _) _) (ticks_le ..)

/-- The clock is the real RAM time and the incoming time is arbitrary. -/
theorem time_le (e : Execution p B t us roots P s z) (hg : Correction.Words B t g)
    (hv : ∀ x ∈ us, ∀ i, bits (x i) ≤ v) :
    z.time ≤ s.time + budget p m n us.length roots.length s.pc g v :=
  e.time.trans (Nat.add_le_add_left (charge_le _ _ _ hg hv) _)

/-- A bound with no additional hypotheses. The serialized bit length
bounds all original rational fields and the other width uses just moves. -/
def wireBudget (p : Plan) (B : Basis m n) (t : Fin m → ℚ) (us : List (Coeff n)) (R pc : ℕ) :=
  budget p m n us.length R pc (Spec.cvpBits B t).length (coeffWidth 0 us)

theorem wire_time (e : Execution p B t us roots P s z) :
    z.time ≤ s.time + wireBudget p B t us roots.length s.pc :=
  time_le e (Correction.wire_words B t) fun x hx =>
    CVP.ResidentPack.coeff_bits 0 us x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))

theorem prefix_time (e : Execution p B t us roots P s z)
    {j : ℕ} (hj : j ≤ ticks m n us.length) (hy : y ∈ (run P j s).support) :
    s.time ≤ y.time ∧ y.time ≤ s.time + wireBudget p B t us roots.length s.pc := by
  obtain ⟨z', hz, rest⟩ := LinftySVP.Algorithm.run_support_extend P s y hj hy
  rw [e.law, PMF.mem_support_pure_iff] at hz
  subst z'
  exact ⟨(FasterSVP.RAM.run_mono P _ s y hy).1,
    (FasterSVP.RAM.run_mono P _ y z rest).1.trans (wire_time e)⟩

#print axioms address_le
#print axioms ticks_le
#print axioms charge_le
#print axioms time_le
#print axioms wire_time
#print axioms prefix_time

end CVPRelease.CorrSpace
