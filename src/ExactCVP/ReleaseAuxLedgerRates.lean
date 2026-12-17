import ExactCVP.ReleaseAuxLedgerDriver

/-! # Rates for the component bounds and the complete list price -/
namespace CVPRelease.AuxLedger

open CVP.Parameters (Cost HasRate Schedule Fits cold hot alpha gamma)
open LinkRate (const_rate mul_zero_rate scale_rate)
open TreeTailRate (pow_rate)
open SpineBudget (Reduction)

variable {A B T W : Cost} {D E : ℕ → ℕ} {r : ℝ}

theorem levels_rate (h : HasRate B 0) : HasRate (fun n L => levels (B n L)) 0 :=
  scale_rate 24 (pow_rate (h.add (const_rate 2)) 4)

theorem fields_rate (h : HasRate B 0) : HasRate (fun n L => fields (B n L)) 0 :=
  (scale_rate 3 h).add (mul_zero_rate h
    (((levels_rate h).add (scale_rate 4 (h.add (const_rate 2)))).add (const_rate 4)))

theorem marginBits_rate (h : HasRate B 0) : HasRate (fun n L => marginBits (B n L)) 0 :=
  ((scale_rate 2 (fields_rate h)).add (levels_rate h)).add (const_rate 1)

theorem charge_rate (ha : HasRate A 0) (hb : HasRate B 0) (ht : HasRate T 0) :
    HasRate (fun n L => ReverseRAM.charge (A n L) (B n L) (T n L)) 0 :=
  mul_zero_rate (LayerPrice.unit_rate ha hb) ht

/-- The downward traversal polynomial, including the inner candidate
loop, evaluated at scalar bounds on the original data. -/
theorem down_poly_rate (h : HasRate B 0) :
    HasRate (fun n L => let b := B n L
      SpineRAM.polynomial b b b (9*b+32)) 0 := by
  have e := h.add (const_rate 2)
  have width := (((scale_rate 7 (fields_rate h)).add e).add (levels_rate h)).add (const_rate 1)
  have search := ((const_rate 23).add (scale_rate 6 e)).add
    (mul_zero_rate (pow_rate e 3) ((const_rate 47).add (scale_rate 34 h)))
  have norm := (const_rate 20).add (scale_rate 12 ((scale_rate 7 width).add (const_rate 5)))
  have inner := (((const_rate 39).add search).add norm).add (const_rate 34)
  have iterations := (const_rate 2).add
    ((mul_zero_rate (h.add (const_rate 1)) inner).add (const_rate 3))
  exact charge_rate ((scale_rate 9 h).add (const_rate 32))
    ((scale_rate 36 width).add (const_rate 16)) iterations

theorem down_rate (h : HasRate B 0) : HasRate (fun n L => down (B n L)) 0 :=
  (charge_rate h h (const_rate 46)).add
    ((LayerPrice.move_rate 9 (scale_rate 4 h)).add (down_poly_rate h))

theorem scan_rate (h : HasRate B 0) : HasRate (fun n L => scan (B n L)) 0 := by
  have e := h.add (const_rate 2)
  have width := (((((scale_rate 2 (fields_rate h)).add (scale_rate 2 h)).add
    (scale_rate 24 e)).add (pow_rate e 3)).add (levels_rate h)).add (const_rate 32)
  have ticks := ((const_rate 54).add (scale_rate 7 e)).add (scale_rate 6 (levels_rate h))
  exact (charge_rate ((scale_rate 3 h).add (const_rate 16)) width ticks).add
    (((const_rate 9).add h).add h)

theorem rise_rate (h : HasRate B 0) : HasRate (fun n L => rise (B n L)) 0 := by
  have addr := h.add (const_rate 5)
  have branch := ((const_rate 9).add h).add addr
  exact (LayerPrice.move_rate 4 addr).add
    (mul_zero_rate (h.add (const_rate 1)) ((scan_rate h).add branch))

theorem leave_rate (h : HasRate B 0) : HasRate (fun n L => leave (B n L)) 0 :=
  charge_rate h (((scale_rate 8 h).add (const_rate 6)).add (pow_rate (h.add (const_rate 2)) 3))
    (const_rate 22)

theorem overhead_rate (h : HasRate B 0) : HasRate (fun n L => overhead (B n L)) 0 :=
  ((down_rate h).add (rise_rate h)).add (leave_rate h)

theorem listScalar_rate (h : HasRate B 0) (u : HasRate W 0) :
    HasRate (fun n L => listScalar (B n L) (W n L)) 0 :=
  (overhead_rate h).add (mul_zero_rate ((scale_rate 2 h).add (const_rate 1)) (scalar_rate h u))

theorem listFee_rate (red : Reduction D E r) (h : HasRate B 0) (u : HasRate W 0) :
    HasRate (fun n L => listFee n (D n) (B n L) (W n L)) (1-16*r) :=
  envelope_rate red (listScalar_rate h u)

theorem scheduled {c : Schedule} {ρ δ : ℝ} (fit : Fits c ρ δ)
    (h : HasRate B 0) (u : HasRate W 0) :
    HasRate (fun n L => listFee n (cold c n) (B n L) (W n L)) (1-16*alpha c) ∧
    HasRate (fun n L => listFee n (hot c n) (B n L) (W n L)) (1-16*gamma c) :=
  ⟨listFee_rate (SpineBudget.direct_reduction fit) h u,
    listFee_rate (SpineBudget.hot_reduction fit) h u⟩

#print axioms marginBits_rate
#print axioms down_poly_rate
#print axioms scan_rate
#print axioms overhead_rate
#print axioms listScalar_rate
#print axioms envelope_rate
#print axioms listFee_rate
#print axioms scheduled

end CVPRelease.AuxLedger
