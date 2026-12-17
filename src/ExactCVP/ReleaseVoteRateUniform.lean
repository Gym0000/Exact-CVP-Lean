import ExactCVP.ReleaseVoteRatePadded

/-!
# Uniform rates in the original rank and input length

`HasRate` always uses these two independent arguments. A bank address,
absolute PC or side may grow with any finite exponential rate. Their
binary widths have rate zero. The height or edge width needs rate zero
itself, as does the length of the fixed guest text.
-/

namespace CVPRelease.VoteRate

open LinftySVP.Algorithm CVP.Parameters
open VoteEnter (guestCharge charge window capacity)
open LinkRate (const_rate scale_rate mul_zero_rate addressBits_rate)

/-- The degree can also be read off without unfolding the component costs. -/
theorem coefficient_eq (u : ℕ) :
    coefficient u = 11503948*u^3 + 21604500*u^2 + 96889932*u + 15388608 := by
  unfold coefficient entryFactor
  rw [show Nat.pow (111*u+2) 2 = (111*u+2)^2 from rfl]
  ring

variable {f h F pc p N P w : Cost} {b c r : ℝ}

theorem power_rate (hf : HasRate f 0) (d : ℕ) :
    HasRate (fun i j => (f i j)^d) 0 := by
  induction d with
  | zero => simp only [pow_zero]; exact constant_one
  | succ d ih =>
    simp only [pow_succ]
    exact mul_zero_rate ih hf

theorem coefficient_rate (hf : HasRate f 0) :
    HasRate (fun i j => coefficient (f i j)) 0 := by
  simp only [coefficient_eq]
  exact (((scale_rate _ (power_rate hf 3)).add (scale_rate _ (power_rate hf 2))).add
    (scale_rate _ hf)).add (const_rate _)

theorem workFactor_rate (hf : HasRate f 0) :
    HasRate (fun i j => workFactor (f i j)) 0 :=
  (coefficient_rate hf).mono (fun _ _ => workFactor_le _)

/-- No rate for the source pointer is needed. The two counts need only
a common bound on their sum, even when the time function oscillates. -/
theorem finite_rate (Z : Program) (T : ℕ → ℕ)
    (hh : HasRate h 0) (hf : HasRate F b) (hc : HasRate pc c)
    (amount : HasRate (fun i j => (P i j)^2 + T (P i j)) r)
    (hp : ∀ i j, 2 ≤ P i j) (room : ∀ i j, p i j + capacity (P i j) ≤ F i j) :
    let g := fun i j => guestCharge Z T (Signed.precision (h i j)) (F i j) (p i j) (pc i j) (P i j)
    let e := fun i j => charge (window (h i j) (P i j) (p i j)) (pc i j) (P i j)
    HasRate (fun i j => (g i j).time + (e i j).time) r ∧
    HasRate (fun i j => (g i j).ticks + (e i j).ticks) r := by
  have side : HasRate P r := amount.mono fun i j => by
    rw [pow_two]
    exact (Nat.le_mul_of_pos_right _ (by have := hp i j; omega)).trans (Nat.le_add_right ..)
  have work : HasRate (fun i j => T (P i j)) r := amount.mono (fun _ _ => Nat.le_add_left ..)
  have size := (((((constant_one.add hh).add (addressBits_rate hf)).add
    (addressBits_rate hc)).add (const_rate Z.length)).add (addressBits_rate work)).add
      (addressBits_rate side)
  have bound := (coefficient_rate size).mul amount
  rw [zero_add] at bound
  have both (i j : ℕ) := finite_bound Z T (h i j) (pc i j) (hp i j) (room i j)
  exact ⟨bound.mono fun i j => (both i j).1, bound.mono fun i j => (both i j).2⟩

/-- The degree and solver constant are fixed before choosing rank and
length. No bound on the padded time function is needed for this polynomial. -/
theorem paddedFactor_rate (d K : ℕ) (Z : Program) (hw : HasRate w 0)
    (hn : HasRate N r) (hf : HasRate F b) (hc : HasRate pc c) :
    HasRate (fun i j => paddedFactor d K (w i j) (N i j).size (addressBits (F i j))
      (addressBits (pc i j)) Z.length) 0 := by
  have bits := addressBits_rate hn
  have side := (hw.add (const_rate 3)).add bits
  have height := (hw.add (scale_rate 3 bits)).add constant_one
  have time := (const_rate K).add (scale_rate d side)
  have size := (((((constant_one.add height).add (addressBits_rate hf)).add
    (addressBits_rate hc)).add (const_rate Z.length)).add time).add side
  have dil := scale_rate 2 (hw.add (const_rate 4))
  exact (mul_zero_rate (coefficient_rate size) (power_rate dil 2)).add
    (mul_zero_rate (workFactor_rate size) (scale_rate K (power_rate dil d)))

theorem paddedCoefficient_rate (K : ℕ) (Z : Program) (hw : HasRate w 0)
    (hn : HasRate N r) (hf : HasRate F b) (hc : HasRate pc c) :
    HasRate (fun i j => paddedCoefficient K (w i j) (N i j).size (addressBits (F i j))
      (addressBits (pc i j)) Z.length) 0 :=
  paddedFactor_rate 3 K Z hw hn hf hc

#print axioms coefficient_eq
#print axioms power_rate
#print axioms coefficient_rate
#print axioms workFactor_rate
#print axioms finite_rate
#print axioms paddedFactor_rate
#print axioms paddedCoefficient_rate

end CVPRelease.VoteRate
