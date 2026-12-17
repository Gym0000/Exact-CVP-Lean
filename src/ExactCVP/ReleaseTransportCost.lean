import ExactCVP.ReleaseTransportCode

/-!
# Bit cost of transport

The sharper estimate uses the bit length of the original wire length and
the actual rank. Replacing both by the original length gives a polynomial
in four public quantities. Its degree is at most four.
-/

namespace CVPRelease.Transport

open CVP.Parameters (Cost HasRate)
open LinkRate (const_rate length_rate scale_rate mul_zero_rate addressBits_rate)
open LinftySVP.Algorithm (addressBits Memory)
open LinftySVP.Layered.Main (Window)
open Spec (Coeff)

variable {n L w base src dst : ℕ} {U : Tiny.Change n} {z : Coeff n} {m : Memory}

/-- The first argument bounds the bit length of L. The final argument
bounds the actual rank. All other arguments are bit counts. -/
def priceBound (lenBits w dstBits pcBits rank : ℕ) : ℕ :=
  let a := dstBits + pcBits + 7
  (1 + 3*a + Nat.pow (3*w + 1024*(lenBits+10) + a + 3) 2) * (31 + rank*(10*rank+15))

/-- A polynomial independent of all input contents and unused memory. -/
def overhead (L w dstBits pcBits : ℕ) : ℕ := priceBound L w dstBits pcBits L

theorem Entry.address_bound (h : Entry L w base src dst U z m) (pc : ℕ) :
    addressBits (max (window L w dst n).hi (pc+54)) ≤ dst.size + pc.size + 7 := by
  have rank := Nat.size_le_size ((Nat.le_add_left ..).trans h.vectorEnd : n ≤ dst)
  have data := WalkFinish.sum_size dst n
  have code : (pc+54).size ≤ max pc.size 6 + 1 := WalkFinish.sum_size pc 54
  change (max (dst+n) (pc+54)).size ≤ _
  rcases le_total (dst+n) (pc+54) with le | le
  · rw [max_eq_right le]
    omega
  · rw [max_eq_left le]
    omega

theorem Entry.price (h : Entry L w base src dst U z m) (pc : ℕ) :
    (window L w dst n).unit (pc+54) * ticks n ≤ priceBound L.size w dst.size pc.size n := by
  have addr := h.address_bound pc
  rw [MatVec.price_eq, ticks_eq, priceBound]
  have width : (window L w dst n).width = 3*w + 1024*(L.size+10) := by
    rw [window, powerBits_eq]
  rw [width, Nat.pow_eq]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add (by omega) (Nat.pow_le_pow_left (by omega) _))

theorem price_le (hn : n ≤ L) (w d c : ℕ) :
    priceBound L.size w d c n ≤ overhead L w d c := by
  have bits : L.size ≤ L := Nat.size_le.mpr Nat.lt_two_pow_self
  simp only [overhead, priceBound, Nat.pow_eq]
  gcongr

theorem Entry.cost (h : Entry L w base src dst U z m) (pc : ℕ) :
    (window L w dst n).unit (pc+54) * ticks n ≤ overhead L w dst.size pc.size :=
  (h.price pc).trans (price_le h.rank_le ..)

/-- The polynomial covers the observation fuel too. -/
theorem ticks_le (hn : n ≤ L) (w d c : ℕ) : ticks n ≤ overhead L w d c := by
  rw [ticks_eq, overhead, priceBound]
  refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by positivity))
  gcongr

theorem overhead_rate {b d c : Cost} (hb : HasRate b 0) (hd : HasRate d 0)
    (hc : HasRate c 0) :
    HasRate (fun i L => overhead L (b i L) (d i L) (c i L)) 0 := by
  have a := (hd.add hc).add (const_rate 7)
  have width := (((scale_rate 3 hb).add (scale_rate 1024 (length_rate.add
    (const_rate 10)))).add a).add (const_rate 3)
  have unit := ((const_rate 1).add (scale_rate 3 a)).add (VoteRate.power_rate width 2)
  have fuel := (const_rate 31).add
    (mul_zero_rate length_rate ((scale_rate 10 length_rate).add (const_rate 15)))
  exact mul_zero_rate unit fuel

/-- Finite exponential rates for the two addresses already suffice. -/
theorem rates {b d c : Cost} {r q : ℝ} (hb : HasRate b 0) (hd : HasRate d r)
    (hc : HasRate c q) :
    HasRate (fun i L => overhead L (b i L) (d i L).size (c i L).size) 0 ∧
    HasRate (fun i L => fieldBound L (d i L).size) 0 :=
  ⟨overhead_rate hb (addressBits_rate hd) (addressBits_rate hc),
    fieldBound_rate (addressBits_rate hd)⟩

#print axioms priceBound
#print axioms overhead
#print axioms Entry.price
#print axioms Entry.cost
#print axioms ticks_le
#print axioms overhead_rate
#print axioms rates

end CVPRelease.Transport
