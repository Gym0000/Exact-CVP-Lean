import ExactCVP.ReleaseAtanLoopMachin

/-!
# Sufficient widths depending only on the inputs

A quadratic bound in the number of iterations suffices because the power
gains at most two argument widths per round and the odd word gains at most
one bit. These estimates are optional. The run laws with explicit prefix
bounds can use a smaller window.
-/

namespace CVPRelease.AtanLoop

open LinftySVP.Algorithm LinftySVP.Layered.Main
open RSA.RAM.Lib.Compose
open Series

/-- Common field budget for an argument of at most `C` bits and `k` steps. -/
def fieldBudget (C k : ℕ) : ℕ := (k+1)^2 * (C+1)

theorem fieldBudget_mono {C i k : ℕ} (h : i ≤ k) : fieldBudget C i ≤ fieldBudget C k :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.succ_le_succ h) 2)

/-- The final summand is slack. The preceding terms pay for both factors of
the common multiplier and the carry in the numerator. -/
theorem fieldBudget_succ (C i : ℕ) :
    fieldBudget C (i+1) =
      fieldBudget C i + (i+2 + (2*i+1)*C) + 1 + (2*C+i) := by
  unfold fieldBudget
  ring

private theorem growth {c : ℤ} {C : ℕ} (hc : bits c ≤ C) (i : ℕ) :
    FieldBits (fieldBudget C i) (atan c i) ∧
    bits (atan c i).power ≤ (2*i+1)*C ∧
    bits (atan c i).odd ≤ i+2 ∧ bits (atan c i).sign ≤ 1 := by
  induction i with
  | zero =>
    have b : fieldBudget C 0 = C+1 := by simp [fieldBudget]
    rw [b]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp only [atan, Atan.start]
    · exact Nat.zero_le _
    · exact Nat.succ_pos _
    · exact hc.trans (Nat.le_succ _)
    · exact Nat.succ_pos _
    · exact Nat.succ_pos _
    · simpa using hc
    · decide
    · decide
  | succ i ih =>
    obtain ⟨fields, power, odd, sign⟩ := ih
    have budget := fieldBudget_succ C i
    have f := product_bits odd power
    have scaled := product_bits fields.num f
    have signed := product_bits sign fields.den
    have num := bits_add_bound _ _ scaled (signed.trans (by omega))
    have den := product_bits fields.den f
    have sq := product_bits hc hc
    have powField := product_bits fields.power sq
    have powNext := product_bits power sq
    have expand : (2*(i+1)+1)*C = (2*i+1)*C + (C+C) := by ring
    have oddNext := bits_add_bound _ (2 : ℤ) odd (by change 2 ≤ i+2; omega)
    have signNext : bits (-(atan c i).sign) ≤ 1 := by
      simpa [bits, FasterSVP.RAM.bits] using sign
    rw [atan]
    refine ⟨⟨num.trans ?_, den.trans ?_, powField.trans ?_, oddNext.trans ?_,
      signNext.trans ?_⟩, powNext.trans ?_, oddNext.trans ?_, signNext⟩ <;> omega

/-- This includes the zero-term state for every signed argument, including zero. -/
theorem passBits_of_le {c : ℤ} {C k n : ℕ} (hc : bits c ≤ C) (hk : k ≤ n) :
    PassBits (fieldBudget C n) c k := by
  intro i hi
  have h := (growth hc i).1
  have b := fieldBudget_mono (C := C) (hi.trans hk)
  exact ⟨h.num.trans b, h.den.trans b, h.power.trans b, h.odd.trans b, h.sign.trans b⟩

/-- Triple the field budget to pay for all intermediate products. -/
def atanWidth (c : ℤ) (k : ℕ) : ℕ := 3 * fieldBudget (bits c) k

/-- Both arguments have at most eight bits. The longer pass uses one extra term. -/
def piWidth (j : ℕ) : ℕ := 3 * fieldBudget 8 (2*(j+1)+1)

theorem piWidth_eq (j : ℕ) : piWidth j = 27 * (2*j+4)^2 := by
  unfold piWidth fieldBudget
  ring

/-- The pair returned to a subsequent RAM computation also fits the same width. -/
theorem piRatio_output_bits (j : ℕ) :
    bits (piRatio j).1 ≤ piWidth j ∧ bits (piRatio j).2 ≤ piWidth j :=
  piRatio_bits (B := fieldBudget 8 (2*(j+1)+1)) le_rfl
    (passBits_of_le (by decide) (Nat.le_succ _)) (passBits_of_le (by decide) le_rfl)

variable {w : Window} {m : Memory} {c : ℤ} {k j : ℕ}

/-- No mathematical assumptions on intermediate values are needed at this width. -/
theorem atan_run_of_width (room : ctl < w.hi) (wide : atanWidth c k ≤ (w.env 0).width)
    (hc : m 200 = c) (hk : m 201 = (k : ℤ)) :
    Runs w atanText m (atanTicks k) passRegs (fun u => FieldsAt u (atan c k)) :=
  atan_run room wide (passBits_of_le le_rfl le_rfl) hc hk

/-- A sufficient window bound in terms of the external index alone. -/
theorem piRatio_run_of_width (room : ctl < w.hi) (wide : piWidth j ≤ (w.env 0).width)
    (input : m 202 = (j : ℤ)) :
    Runs w piText m (piTicks j) piRegs (fun u => PairAt u (piRatio j)) :=
  piRatio_run room wide (passBits_of_le (by decide) (Nat.le_succ _))
    (passBits_of_le (by decide) le_rfl) input

end CVPRelease.AtanLoop
