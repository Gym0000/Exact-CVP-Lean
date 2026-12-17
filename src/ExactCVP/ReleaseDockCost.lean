import ExactCVP.ReleaseDockRun

/-!
# A common price for relocatable calls

The exact window uses the *end* PC of the prefix, so the size of the
continuation never enters the cost. Bit ceilings B and L allow one polynomial
to price a sequence of calls at different data and code locations.
-/

namespace CVPRelease.Dock

open LinftySVP.Algorithm LinftySVP.Layered.Main
open Adaptive (Charge)

variable {base N w pc h B L : ℕ}

/-- Deterministic fuel and charged time, independent of the edge values. -/
def charge (base N w pc : ℕ) : Charge :=
  let a := VerifyBlock.bitCount (max (dst base N) (pc+262))
  let e := ShiftBlock.edgeWidth w N
  ⟨ticks N w, (1 + 3*a + Nat.pow (3*e + 30 + a + 3) 2) * ticks N w⟩

theorem charge_eq (base N w pc : ℕ) :
    let a := addressBits (max (dst base N) (pc+262))
    let e := ShiftBlock.edgeWidth w N
    charge base N w pc =
      ⟨ticks N w, (1 + 3*a + (3*e + 30 + a + 3)^2) * ticks N w⟩ := by
  simp only [charge, VerifyBlock.bitCount_eq]
  rfl

theorem charge_unit (base N w pc : ℕ) :
    charge base N w pc = ⟨ticks N w, (window base N w).unit (pc+262) * ticks N w⟩ :=
  charge_eq base N w pc

/-- Width parameter for a family of calls. B and L bound the bit lengths
of the encoded block base and the entry PC, respectively. -/
def scale (N w B L : ℕ) := w + VerifyBlock.bitCount N + B + L + 6

theorem scale_eq (N w B L : ℕ) : scale N w B L = w + N.size + B + L + 6 := by
  rw [scale, VerifyBlock.bitCount_eq]
  rfl

def uniform (N w B L : ℕ) : Charge :=
  let d := scale N w B L
  let n := 117*Nat.pow N 2 + 99*d
  ⟨n, 160*Nat.pow d 2*n⟩

theorem edge_le (N w : ℕ) : ShiftBlock.edgeWidth w N ≤ w + 3*N.size + 5 := by
  rw [ShiftBlock.edgeWidth, ← ShiftBlock.height_eq]
  omega

theorem ticks_le (N w B L : ℕ) : ticks N w ≤ 117*N^2 + 99*scale N w B L := by
  have := edge_le N w
  rw [ticks, ShiftBlock.ticks, pow_two, scale_eq]
  omega

theorem address_le (hb : base.size ≤ B) (hl : pc.size ≤ L) (N w : ℕ) :
    addressBits (max (dst base N) (pc+262)) ≤ 2*scale N w B L := by
  have data := dst_size base N
  have target : (pc+262).size ≤ max pc.size 9 + 1 := WalkFinish.sum_size pc 262
  rw [scale_eq]
  exact ShiftBlock.max_size (by omega) (by omega)

/-- Covers instruction operands, absolute jump targets for pricing, and
the arithmetic value of the guest bank pointer. -/
theorem width_le (hb : base.size ≤ B) (hl : pc.size ≤ L) (N w : ℕ) :
    ((window base N w).env (pc+262)).width + 1 ≤ 12*scale N w B L := by
  have a := address_le hb hl N w
  have e := edge_le N w
  change 3*ShiftBlock.edgeWidth w N + 30 + addressBits (max (dst base N) (pc+262)) + 2 + 1 ≤ _
  rw [scale_eq] at a ⊢
  omega

theorem bank_le (hb : base.size ≤ B) (small : h ≤ ShiftBlock.edgeWidth w N) :
    (bank base N h).size ≤ B + 3*w + 9*N.size + 43 := by
  have a := edge_le N w
  have b := Setup.size_self h
  exact (bank_size base N h).trans (by omega)

/-- The physical bill per instruction uses the log-cost multiplication price. -/
theorem unit_le (hb : base.size ≤ B) (hl : pc.size ≤ L) (N w : ℕ) :
    (window base N w).unit (pc+262) ≤ 160*(scale N w B L)^2 := by
  let d := scale N w B L
  have pos : 0 < d := Nat.succ_pos _
  have sq : d ≤ d^2 := by rw [pow_two]; exact Nat.le_mul_self _
  have a : addressBits (max (dst base N) (pc+262)) ≤ 2*d := address_le hb hl N w
  have b : (((window base N w).env (pc+262)).width + 1)^2 ≤ (12*d)^2 :=
    Nat.pow_le_pow_left (width_le hb hl N w) 2
  rw [mul_pow] at b
  change 1 + 3 * addressBits (max (dst base N) (pc+262)) +
    (((window base N w).env (pc+262)).width + 1)^2 ≤ 160*d^2
  omega

theorem charge_fits (hb : base.size ≤ B) (hl : pc.size ≤ L) (N w : ℕ) :
    (charge base N w pc).fits (uniform N w B L) := by
  rw [charge_unit]
  exact ⟨ticks_le .., Nat.mul_le_mul (unit_le hb hl N w) (ticks_le ..)⟩

/-- Uniform quadratic dependence on the number of rows, with a cubic
factor in the coefficient and address widths. -/
theorem polynomial (pos : 0 < N) (hb : base.size ≤ B) (hl : pc.size ≤ L) (w : ℕ) :
    let d := scale N w B L
    (charge base N w pc).fits ⟨216*N^2*d, 34560*N^2*d^3⟩ := by
  intro d
  have dn : 1 ≤ d := Nat.succ_pos _
  have sq : 1 ≤ N^2 := Nat.pow_pos pos
  have inc : 117*N^2 + 99*d ≤ 216*N^2*d := by
    have := Nat.le_mul_of_pos_right (N^2) dn
    have := Nat.le_mul_of_pos_left d sq
    rw [Nat.mul_assoc 216]
    omega
  obtain ⟨steps, price⟩ := charge_fits hb hl N w
  refine ⟨steps.trans inc, price.trans ?_⟩
  change 160*d^2*(117*N^2 + 99*d) ≤ 34560*N^2*d^3
  exact (Nat.mul_le_mul_left (160*d^2) inc).trans_eq (by ring)

/-- Componentwise monotonicity for actual addresses, useful when pricing
several placements against one outer memory and code bound. -/
theorem charge_mono {base' pc' : ℕ} (hb : base ≤ base') (hl : pc ≤ pc') (N w : ℕ) :
    (charge base N w pc).fits (charge base' N w pc') := by
  have a : addressBits (max (dst base N) (pc+262)) ≤
      addressBits (max (dst base' N) (pc'+262)) :=
    Nat.size_le_size (max_le_max (Nat.add_le_add_right hb _) (Nat.add_le_add_right hl _))
  rw [charge_eq, charge_eq]
  exact ⟨le_rfl, Nat.mul_le_mul_right _ (Nat.add_le_add (by omega)
    (Nat.pow_le_pow_left (by omega) _))⟩

#print axioms charge
#print axioms scale
#print axioms uniform
#print axioms charge_eq
#print axioms width_le
#print axioms bank_le
#print axioms charge_fits
#print axioms polynomial
#print axioms charge_mono

end CVPRelease.Dock
