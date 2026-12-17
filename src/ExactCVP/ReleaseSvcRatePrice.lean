import ExactCVP.ReleaseNetCall
import ExactCVP.ReleaseLinkRate
import ExactCVP.ReleaseWeakStable
import ExactCVP.ReleaseParameters

/-!
# Logarithmic cost of the returning decoded call

All cost functions below take the original rank and original input length.
The guest time argument already bounds the selected queries. In particular,
there is no substitution of a larger length into an arbitrary guest clock.
-/

namespace CVPRelease.SvcRate

open CVP.Parameters
open LinftySVP.Algorithm (addressBits)
open LinkRate (const_rate scale_rate mul_zero_rate succ_rate addressBits_rate)

variable {F p pc l T J : Cost} {ρ b a r : ℝ}

/-- A placement may even have superexponential numerical values. -/
def SmallBits (f : Cost) : Prop := HasRate (fun n L => addressBits (f n L)) 0

theorem smallBits_of_le {f g : Cost} (hg : HasRate g r) (le : ∀ n L, f n L ≤ g n L) :
    SmallBits f := addressBits_rate (hg.mono le)

theorem SmallBits.shift (h : SmallBits pc) (k : ℕ) :
    SmallBits (fun n L => pc n L + k) :=
  ((h.add (const_rate (addressBits k))).add constant_one).mono
    (fun _ _ => Clear.bits_add_le ..)

/-- A fixed polynomial power does not need a slack-dependent degree. -/
theorem pow_rate {f : Cost} (hf : HasRate f 0) (k : ℕ) :
    HasRate (fun n L => f n L ^ k) 0 := by
  induction k with
  | zero => simpa only [pow_zero] using constant_one
  | succ k ih => simpa only [pow_succ] using mul_zero_rate ih hf

theorem cap_rate (hl : HasRate l 0) :
    HasRate (fun n L => ShortBits.cap (l n L)) 0 :=
  mul_zero_rate hl hl

/-- Each initial journal entry includes its own physical destination width. -/
theorem journal_rate (hF : SmallBits F) (hl : HasRate l 0) :
    HasRate (fun n L => Guest.logBits (F n L) (List.range (l n L + 1))) 0 :=
  (mul_zero_rate (hl.add constant_one)
    ((hF.add (addressBits_rate hl)).add (const_rate 2))).mono
      (fun _ _ => LinkRate.logBits_range_le ..)

/-- The cost per simulated step uses the width of the compiled return PC
and of the journal capacity, even for an empty guest. -/
theorem invoke_rate (hr : 0 ≤ ρ) (hF : SmallBits F) (hp : SmallBits pc)
    (hl : HasRate l 0) (ht : HasRate T ρ) (size : ℕ) :
    HasRate (fun n L => Invoke.allowance (F n L) (pc n L) size (T n L)
      (List.range (l n L + 1))) ρ := by
  have hj := LinkRate.capacity_rate hr (hl.raise hr) ht
  have step := scale_rate 4096 (((constant_one.add hF).add
    (hp.shift (Simulation.stride * size))).add (addressBits_rate hj))
  simp only [Invoke.allowance, List.length_range]
  exact (((journal_rate hF hl).raise hr).add (scale_rate 64 ht)).add
    (mul_zero_rate (succ_rate hr ht) step)

/-- The exporter visits at most the output capacity, independently of
the number of guest steps. Guest word widths are paid separately by space. -/
theorem copy_rate {cap : Cost} (hF : SmallBits F) (hp : SmallBits pc)
    (hc : HasRate cap 0) (slots : Cost) :
    HasRate (fun n L => (1 + min (cap n L) (slots n L)) *
      (1 + addressBits (F n L) + addressBits (pc n L))) 0 :=
  mul_zero_rate (constant_one.add (hc.mono fun _ _ => min_le_left ..))
    ((constant_one.add hF).add hp)

/-- The copy and erasure terms of the actual linked budget. Only erasure
iterates over the full journal. -/
theorem export_rate {cap : Cost} (hr : 0 ≤ ρ) (hF : SmallBits F) (hp : SmallBits pc)
    (hc : HasRate cap 0) (hj : HasRate J ρ) (ht : HasRate T ρ) :
    HasRate (fun n L => Export.overhead (F n L) (pc n L) (cap n L) (J n L) (T n L)) ρ := by
  have copy := copy_rate hF hp hc J
  have clear := mul_zero_rate (succ_rate hr hj)
    (((constant_one.add hF).add (addressBits_rate hj)).add (hp.shift 20))
  exact (scale_rate 224 (succ_rate hr ((copy.raise hr).add ht))).add (scale_rate 201 clear)

theorem linkedBudget_rate (hr : 0 ≤ ρ) (hF : SmallBits F) (hp : SmallBits pc)
    (hl : HasRate l 0) (ht : HasRate T ρ) (size : ℕ) :
    HasRate (fun n L => Export.linkedBudget (F n L) (pc n L) size
      (ShortBits.cap (l n L)) (T n L) (List.range (l n L + 1))) ρ := by
  have hj := LinkRate.capacity_rate hr (hl.raise hr) ht
  simp only [Export.linkedBudget, List.length_range]
  exact (scale_rate 201 (invoke_rate hr hF hp hl ht size)).add
    (export_rate hr hF (hp.shift (Simulation.stride * size)) (cap_rate hl) hj ht)

/-- Includes the setup multiplication and the entire installation loop. -/
theorem vector_rate (hr : 0 ≤ ρ) (hF : SmallBits F) (hp : SmallBits p) (hb : SmallBits pc)
    (hl : HasRate l 0) (ht : HasRate T ρ) (size : ℕ) :
    HasRate (fun n L => VectorCall.price (F n L) (p n L) (pc n L) size (l n L) (T n L)) ρ := by
  have w := addressBits_rate hl
  have setup := (((const_rate 17).add hp).add w).add
    ((const_rate 25).add (mul_zero_rate (w.add constant_one) (w.add constant_one)))
  have install := mul_zero_rate (scale_rate 308 (hl.add constant_one))
    ((constant_one.add hF).add (hb.shift 2))
  exact ((setup.add install).raise hr).add (linkedBudget_rate hr hF (hb.shift 17) hl ht size)

/-- The tag gate and its reserve for relocating the decoder's jumps. -/
theorem gate_rate (hr : 0 ≤ ρ) (hF : SmallBits F) (hb : SmallBits pc)
    (hl : HasRate l 0) (ht : HasRate T ρ) (size : ℕ) :
    HasRate (fun n L => Tags.allowance (F n L) (Tags.gatePC (pc n L) size)
      (ShortBits.cap (l n L)) (T n L)) ρ :=
  ((scale_rate 275 (mul_zero_rate (constant_one.add (cap_rate hl))
    ((constant_one.add hF).add (hb.shift (48 + 16 * size))))).raise hr).add (scale_rate 6 ht)

/-- The deterministic 45-instruction suffix includes parsing and rank comparison. -/
theorem decode_overhead_rate (hF : SmallBits F) (hl : HasRate l 0) :
    HasRate (fun n L => Decode.overhead (F n L) (ShortBits.cap (l n L))) 0 := by
  have hc := cap_rate hl
  have w := (hc.add (scale_rate 5 hF)).add (const_rate 6)
  exact mul_zero_rate (((constant_one.add (scale_rate 3 hF)).add (pow_rate w 2)).add
    (const_rate 7)) ((scale_rate 22 hc).add (const_rate 18))

/-- The full price of the placed call, assuming only bounds on binary widths. -/
theorem price_rate_of_bits (hr : 0 ≤ ρ) (hF : SmallBits F) (hp : SmallBits p)
    (hb : SmallBits pc) (hl : HasRate l 0) (ht : HasRate T ρ) (size : ℕ) :
    HasRate (fun n L => Decode.price (F n L) (p n L) (pc n L) size (l n L) (T n L)) ρ :=
  ((vector_rate hr hF hp hb hl ht size).add (gate_rate hr hF hb hl ht size)).add
    ((decode_overhead_rate hF hl).raise hr)

/-- The three placement rates can be unrelated and arbitrarily large. -/
theorem price_rate (hr : 0 ≤ ρ) (hF : HasRate F b) (hp : HasRate p a)
    (hb : HasRate pc r) (hl : HasRate l 0) (ht : HasRate T ρ) (size : ℕ) :
    HasRate (fun n L => Decode.price (F n L) (p n L) (pc n L) size (l n L) (T n L)) ρ :=
  price_rate_of_bits hr (addressBits_rate hF) (addressBits_rate hp) (addressBits_rate hb)
    hl ht size

#print axioms Decode.text
#print axioms Decode.code
#print axioms Decode.price
#print axioms price_rate_of_bits
#print axioms price_rate

end CVPRelease.SvcRate
