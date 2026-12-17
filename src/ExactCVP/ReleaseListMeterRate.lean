import ExactCVP.ReleaseListMeterSpace

/-!
# A scalar price for the instructions outside the reverse traversal

The four terms pay for 46 save instructions, nine setup instructions,
the loop in the 230-instruction descent image and the final 22 instructions.
The loop uses its full polynomial execution bound.
-/

namespace CVPRelease.ListMeter

open CVP.Parameters (Cost HasRate)
open LinkRate (const_rate scale_rate mul_zero_rate)
open SvcRate (pow_rate)
open LayerPrice (expanded expanded_rate)

/-- The sum of the fourteen descriptor word widths is at most 14*b. -/
def saveBound (b : ℕ) := ReverseRAM.charge (b+5) (14*b) 46

/-- Clearing can add the width of the common denominator to that of a numerator. -/
def cacheBound (b : ℕ) := expanded (2*b)

def setupBound (b : ℕ) := (28 + Nat.pow (b+b+(b+5)+cacheBound b+12) 2)*9

/-- The PC in the descent price is the one just past all 285 instructions. -/
def downAddress (b : ℕ) := 2*b + 5*b + (b+10) + 32 + (b+5)

def downBound (b : ℕ) := SpineRAM.polynomial b b (cacheBound b) (downAddress b)

def firstBound (b : ℕ) := saveBound b + (setupBound b + downBound b)

/-- Rank, selected index, ceiling, column pointer, canonical scale, cache
pointer and the two descriptor fields fetched on return, in program order. -/
def returnBits (b : ℕ) := b + Nat.pow (2*b) 3 + ceilingBits b b b + b + b + b + b + b

def lastBound (b : ℕ) := ReverseRAM.charge (b+14) (returnBits b) 22

/-- A common scalar price for the two deterministic parts of ListSpine. -/
def Unit (b : ℕ) := firstBound b + lastBound b

theorem polynomial_mono {n r f a n' r' f' a' : ℕ}
    (hn : n ≤ n') (hr : r ≤ r') (hf : f ≤ f') (ha : a ≤ a') :
    SpineRAM.polynomial n r f a ≤ SpineRAM.polynomial n' r' f' a' := by
  simp only [SpineRAM.polynomial, Nat.pow_eq]
  gcongr

theorem Unit_mono : Monotone Unit := by
  intro b c le
  have he : cacheBound b ≤ cacheBound c := by
    unfold cacheBound expanded GramActual.field
    gcongr
  have down : downBound b ≤ downBound c :=
    polynomial_mono le le he (by unfold downAddress; omega)
  unfold Unit firstBound
  refine Nat.add_le_add (Nat.add_le_add (RootReturn.charge_mono (by omega) (by omega))
    (Nat.add_le_add ?_ down)) ?_
  · simp only [setupBound, Nat.pow_eq]
    gcongr
  · simp only [lastBound, ReverseRAM.charge, returnBits, ceilingBits, Nat.pow_eq]
    gcongr

variable {f u v a : Cost}

/-- Closure of the actual descent formula under independent substitutions
for rank, rank bits, field bits and address bits. -/
theorem polynomial_rate (hf : HasRate f 0) (hu : HasRate u 0)
    (hv : HasRate v 0) (ha : HasRate a 0) :
    HasRate (fun n L => SpineRAM.polynomial (f n L) (u n L) (v n L) (a n L)) 0 := by
  have e := hu.add (const_rate 2)
  have fourth := scale_rate 24 (pow_rate e 4)
  have h := (scale_rate 3 hv).add
    (mul_zero_rate hf ((fourth.add (scale_rate 4 e)).add (const_rate 4)))
  have w := (((scale_rate 7 h).add e).add fourth).add (const_rate 1)
  have scan := ((const_rate 23).add (scale_rate 6 e)).add
    (mul_zero_rate (pow_rate e 3) ((const_rate 47).add (scale_rate 34 hf)))
  have norm := (const_rate 20).add (scale_rate 12 ((scale_rate 7 w).add (const_rate 5)))
  have loops := mul_zero_rate (hf.add (const_rate 1))
    ((((const_rate 39).add scan).add norm).add (const_rate 34))
  have ticks := (const_rate 2).add (loops.add (const_rate 3))
  have width := (((scale_rate 36 w).add (const_rate 16)).add ha).add (const_rate 3)
  exact mul_zero_rate (((const_rate 1).add (scale_rate 3 ha)).add (pow_rate width 2)) ticks

theorem charge_rate (ha : HasRate a 0) (hf : HasRate f 0) (k : ℕ) :
    HasRate (fun n L => ReverseRAM.charge (a n L) (f n L) k) 0 :=
  mul_zero_rate (((const_rate 1).add (scale_rate 3 ha)).add
    (pow_rate ((hf.add ha).add (const_rate 3)) 2)) (const_rate k)

theorem firstBound_rate (hf : HasRate f 0) :
    HasRate (fun n L => firstBound (f n L)) 0 := by
  have addr := hf.add (const_rate 5)
  have save := charge_rate addr (scale_rate 14 hf) 46
  have cache := expanded_rate (scale_rate 2 hf)
  have width := (((hf.add hf).add addr).add cache).add (const_rate 12)
  have setup := mul_zero_rate ((const_rate 28).add (pow_rate width 2)) (const_rate 9)
  have limit := ((((scale_rate 2 hf).add (scale_rate 5 hf)).add
    (hf.add (const_rate 10))).add (const_rate 32)).add addr
  exact save.add (setup.add (polynomial_rate hf hf cache limit))

theorem lastBound_rate (hf : HasRate f 0) :
    HasRate (fun n L => lastBound (f n L)) 0 := by
  have width := (hf.add (pow_rate (scale_rate 2 hf) 3)).add (ceilingBits_rate hf hf hf)
  exact charge_rate (hf.add (const_rate 14)) (((((width.add hf).add hf).add hf).add hf).add hf) 22

theorem Unit_rate (hf : HasRate f 0) : HasRate (fun n L => Unit (f n L)) 0 :=
  (firstBound_rate hf).add (lastBound_rate hf)

#print axioms Unit
#print axioms polynomial_mono
#print axioms Unit_mono
#print axioms polynomial_rate
#print axioms charge_rate
#print axioms firstBound_rate
#print axioms lastBound_rate
#print axioms Unit_rate

end CVPRelease.ListMeter
