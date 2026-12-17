import ExactCVP.ReleaseIssuedWire

/-! # Additive prices with no observation clock in either host fragment -/

namespace CVPRelease.Issued

open LinftySVP.Algorithm (Program State bits addressBits)
open ShortBits (cap)
open Spec (Basis svpBits)

open QueryRAM (charge capacity width wireTicks wirePoly wordPoly pricePoly)

variable {m n q r p w l k T : ℕ} {a : ℤ} {Q : Basis m n} {H S : Program} {s u v : State}

variable {pc sz : ℕ}

/-- The two deterministic prices use the actual return PCs. -/
def wirePrice (p pc m n w : ℕ) :=
  charge (p + capacity m n w) (pc+125) (width m n w) (wireTicks m n w)

def setupPrice (p pc l f : ℕ) := charge (frontier p l) (pc+137) f 12

def price (p pc sz m n w f l T : ℕ) :=
  wirePrice p pc m n w + setupPrice p pc l f +
    Decode.price (frontier p l) p (pc+137) sz l T

def ticks (m n w l T : ℕ) := wireTicks m n w + 12 + Decode.ticks l T

theorem charge_ge (hi pc w k : ℕ) : k ≤ charge hi pc w k := by
  unfold charge
  exact Nat.le_mul_of_pos_left _ (by omega)

theorem ticks_le_price (p pc sz m n w f l T : ℕ) :
    ticks m n w l T ≤ price p pc sz m n w f l T :=
  Nat.add_le_add (Nat.add_le_add (charge_ge ..) (charge_ge ..)) (SvcRate.ticks_le_price ..)

theorem Built.time (h : Built H S s u v k p q r w a Q) :
    v.time ≤ s.time + (wirePrice p s.pc m n w +
      setupPrice p s.pc (svpBits Q).length (bits a)) := by
  have hw := h.wire.time
  have hp := h.prolog.time
  rw [h.wire.pc, QueryRAM.wire_size] at hw
  rw [h.pc] at hp
  rw [← Nat.add_assoc]
  exact hp.trans (Nat.add_le_add_right hw _)

/-- Polynomial bounds take magnitude widths for p, pc, X, e, D and the
multiplier. The dimensions also account for the number of input words. -/
def lengthPoly (m n w : ℕ) := (2 * wordPoly m n w + 2) * (2 + 2*(m*n)) + 1

def addressPoly (P I m n w : ℕ) :=
  let c := lengthPoly m n w
  P + I + c + 2*c*c + 142

def setupPoly (P I m n w f : ℕ) :=
  let h := addressPoly P I m n w
  (1 + 3*h + (f+h+3)^2) * 12

def hostPoly (P I m n w f : ℕ) :=
  pricePoly (addressPoly P I m n w) m n w (wirePoly m n w) + setupPoly P I m n w f

private theorem add_width (i j : ℕ) : (i+j).size ≤ i.size+j+1 := by
  have small : j.size ≤ j := Nat.size_le.mpr Nat.lt_two_pow_self
  have h : bits ((i : ℤ)+j) ≤ i.size+j+1 :=
    LinftySVP.Algorithm.bits_add_bound _ _ (Nat.le_add_right ..)
      (small.trans (Nat.le_add_left ..))
  rw [← Nat.cast_add] at h
  exact h

theorem address_bound (fit : 1+l ≤ capacity m n w) :
    addressBits (max (p + capacity m n w) (pc+125)) ≤ addressPoly p.size pc.size m n w ∧
    addressBits (max (frontier p l) (pc+137)) ≤ addressPoly p.size pc.size m n w := by
  have le : capacity m n w ≤ lengthPoly m n w := QueryRAM.capacity_poly ..
  have ll : l ≤ lengthPoly m n w := by omega
  have sq := Nat.mul_le_mul ll ll
  have ht : frontier p l = p + (l+2+l*l+l*l) := by unfold frontier dst out cap; omega
  have h1 := add_width p (capacity m n w)
  have h2 := add_width p (l+2+l*l+l*l)
  have h3 := add_width pc 125
  have h4 := add_width pc 137
  rw [ht]
  change Nat.size (max _ _) ≤ _ ∧ Nat.size (max _ _) ≤ _
  simp only [max_def, addressPoly, Nat.mul_assoc 2]
  split_ifs <;> omega

theorem setup_poly (fit : 1+l ≤ capacity m n w) (f : ℕ) :
    setupPrice p pc l f ≤ setupPoly p.size pc.size m n w f := by
  rw [setupPrice, charge, DenomRAM.addrLen_eq, setupPoly]
  have hi := (address_bound (p := p) (pc := pc) fit).2
  gcongr

theorem price_le (fit : 1+l ≤ capacity m n w) (f : ℕ) :
    price p pc sz m n w f l T ≤ hostPoly p.size pc.size m n w f +
      Decode.price (frontier p l) p (pc+137) sz l T := by
  apply Nat.add_le_add_right
  apply Nat.add_le_add _ (setup_poly fit f)
  apply (QueryRAM.price_poly (hi := p + capacity m n w) (pc := pc+125)
    (QueryRAM.wire_poly m n w)).trans
  have hi := (address_bound (p := p) (pc := pc) fit).1
  unfold pricePoly
  gcongr

#print axioms add_width
#print axioms price
#print axioms ticks_le_price
#print axioms Built.time
#print axioms price_le

end CVPRelease.Issued
