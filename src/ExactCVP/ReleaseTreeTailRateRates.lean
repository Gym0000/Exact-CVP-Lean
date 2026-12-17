import ExactCVP.ReleaseTreeTailRateCost

/-!
# Uniform rates

Numerical counts are retained only in the volume. The cap on the number
of new addresses may be large, but its size has rate zero. All assertions
are uniform in the original rank and length, including length zero.
-/

namespace CVPRelease.TreeTailRate

open CVP.Parameters
open LinkRate (const_rate scale_rate mul_zero_rate)
open ForestLoop (Batch)
open FreshForest (Ports reserve)
open ForestArgs (Args)
open EndLeaf (Request)

/-- A numerical cap independent of the particular batch, including batches
with zero repetitions. Only its bit length will be used in a unit price. -/
def spaceCap (b : ℕ) := Nat.pow 2 (4*b+9)

theorem spaceCap_size (b : ℕ) : (spaceCap b).size = 4*b+10 := Nat.size_pow

theorem allocation_le {D c b : ℕ} {t : Batch} {q : Request t.d t.r D c}
    (h : BatchInputs t q b) :
    reserve t q < spaceCap b ∧ advance t.count t.k t.cap b < spaceCap b ∧
    t.last (reserve t q) < t.base + spaceCap b := by
  have one : reserve t q < spaceCap b :=
    Nat.size_le.mp ((reserve_bits h).trans (show 3*b+9 ≤ 4*b+9 by omega))
  have allTrees : advance t.count t.k t.cap b < spaceCap b :=
    Nat.size_le.mp (advance_bits h.reps h.arrivals h.quota)
  exact ⟨one,allTrees,(last_le h.toShape).trans_lt (Nat.add_lt_add_left allTrees _)⟩

variable {B H L K A N V : Cost} {ρ σ : ℝ}

theorem pow_rate (h : HasRate B 0) (d : ℕ) :
    HasRate (fun n l => Nat.pow (B n l) d) 0 := by
  induction d with
  | zero => exact constant_one
  | succ d ih => exact mul_zero_rate ih h

theorem cells_rate (h : HasRate B 0) : HasRate (fun n l => cells (B n l)) 0 :=
  ((scale_rate 3 (pow_rate h 2)).add (scale_rate 10 h)).add (const_rate 29)

theorem R_rate (h : HasRate B 0) : HasRate (fun n l => R (B n l)) 0 :=
  ((scale_rate 8 (cells_rate h)).add (scale_rate 64 h)).add (const_rate 256)

theorem poly_rate (h : HasRate B 0) : HasRate (fun n l => poly (B n l)) 0 :=
  scale_rate TreeAppend.factor (pow_rate (R_rate h) 21)

theorem reserveUnit_rate (h : HasRate B 0) :
    HasRate (fun n l => reserveUnit (B n l)) 0 :=
  ((scale_rate 5 (pow_rate h 2)).add (scale_rate 5 h)).add (cells_rate h)

theorem arenaUnit_rate (h : HasRate B 0) :
    HasRate (fun n l => arenaUnit (B n l)) 0 :=
  h.add (reserveUnit_rate h)

theorem inputCap_rate (h : HasRate B 0) : HasRate (fun n l => inputCap (B n l)) 0 :=
  (scale_rate 19 ((const_rate 40).add (scale_rate 8 h))).add (scale_rate 48 (pow_rate h 2))

theorem spaceCap_size_rate (h : HasRate B 0) :
    HasRate (fun n l => (spaceCap (B n l)).size) 0 :=
  ((scale_rate 4 h).add (const_rate 10)).mono (fun _ _ => (spaceCap_size _).le)

theorem jump_rate (h : HasRate B 0) : HasRate (fun n l => jump (B n l)) 0 :=
  (scale_rate 5 h).add (const_rate 31)

theorem setupCost_rate (h : HasRate B 0) :
    HasRate (fun n l => setupCost (B n l)) 0 :=
  scale_rate 139904 (pow_rate (scale_rate 2 h) 3)

theorem fullUnit_rate (h : HasRate B 0) (time : HasRate H 0) (leaf : HasRate L 0) :
    HasRate (fun n l => fullUnit (B n l) (H n l) (L n l)) 0 :=
  (((setupCost_rate h).add (scale_rate 2 (jump_rate h))).add time).add
    (poly_rate ((scale_rate 2 h).add leaf))

/-- The common unit introduces no additional exponential rate. -/
theorem unit_rate (h : HasRate B 0) : HasRate (fun n l => unit (B n l)) 0 :=
  scale_rate 2 (fullUnit_rate (inputCap_rate h) h h)

/-- The only numerical factors are repetitions and the sum of arrivals,
quota and one. In particular the number of keys and box size are absent. -/
theorem volume_rate (count : HasRate N ρ) (arrivals : HasRate K σ) (quota : HasRate A σ)
    (nonneg : 0 ≤ σ) :
    HasRate (fun n l => volume (N n l) (K n l) (A n l)) (ρ+σ) :=
  count.mul ((arrivals.add quota).add (constant_one.raise nonneg))

theorem advance_rate (h : HasRate B 0)
    (v : HasRate (fun n l => volume (N n l) (K n l) (A n l)) ρ) :
    HasRate (fun n l => advance (N n l) (K n l) (A n l) (B n l)) ρ :=
  mul_zero_rate v (arenaUnit_rate h)

/-- This size assertion needs no rate on the numerical volume. -/
theorem advance_size_rate (h : HasRate B 0)
    (count : ∀ n l, (N n l).size ≤ B n l) (arrivals : ∀ n l, (K n l).size ≤ B n l)
    (quota : ∀ n l, (A n l).size ≤ B n l) :
    HasRate (fun n l => (advance (N n l) (K n l) (A n l) (B n l)).size) 0 :=
  ((scale_rate 4 h).add (const_rate 9)).mono
    (fun n l => advance_bits (count n l) (arrivals n l) (quota n l))

theorem price_rate (v : HasRate V ρ) (h : HasRate B 0) :
    HasRate (fun n l => V n l * unit (B n l)) ρ :=
  mul_zero_rate v (unit_rate h)

section BatchFamily

variable {D C PC : Cost} {T : ℕ → ℕ → Batch} {P : ℕ → ℕ → Ports} {mode : ℕ → ℕ → Bool}
    {Q : ∀ n l, Request (T n l).d (T n l).r (D n l) (C n l)}

theorem tailPrice_rate {a : ℕ → ℕ → TreeHead.Args}
    (h : HasRate B 0) (v : HasRate (fun n l => (a n l).k + (a n l).cap + 1) ρ)
    (args : ∀ n l, Counters (a n l) (B n l))
    (leaf : ∀ n l, LeafBounds (mode n l) (T n l) (Q n l) (a n l) (PC n l) (B n l)) :
    HasRate (fun n l => FreshForest.tailPrice (mode n l) (T n l) (Q n l) (a n l) (PC n l)) ρ :=
  (mul_zero_rate v (poly_rate h)).mono (fun n l => tailPrice_le (args n l) (leaf n l))

theorem reserve_rate (h : HasRate B 0)
    (v : HasRate (fun n l => (T n l).k + (T n l).cap + 1) ρ)
    (shape : ∀ n l, Shape (T n l) (Q n l) (B n l)) :
    HasRate (fun n l => reserve (T n l) (Q n l)) ρ :=
  (mul_zero_rate v (reserveUnit_rate h)).mono (fun n l => reserve_le (shape n l))

/-- The whole three-index maximum has the rate of a single batch, with
no rate assumption on the number of points in the index box. -/
theorem bound_rate (h : HasRate B 0) (time : HasRate H 0) (leaf : HasRate L 0)
    (v : HasRate (fun n l => (T n l).k + (T n l).cap + 1) ρ)
    (inputs : ∀ n l, BatchInputs (T n l) (Q n l) (B n l))
    (heads : ∀ n l, UniformHead (mode n l) (T n l) (Q n l) (P n l) (PC n l) (H n l) (L n l)) :
    HasRate (fun n l => FreshForest.bound (mode n l) (T n l) (Q n l) (P n l) (PC n l)) ρ := by
  apply (mul_zero_rate v (time.add (poly_rate ((scale_rate 2 h).add leaf)))).mono
  intro n l
  rw [Nat.mul_add]
  exact (bound_le (inputs n l) (heads n l)).trans
    (Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) _)

end BatchFamily

section Family

variable {D C PC : Cost} {X : ℕ → ℕ → Args} {P : ℕ → ℕ → Ports} {mode : ℕ → ℕ → Bool}
    {Q : ∀ n l, Request (X n l).d (X n l).tail (D n l) (C n l)}

theorem reserve_size_rate (h : HasRate B 0)
    (inputs : ∀ n l, Inputs (X n l) (Q n l) (PC n l) (B n l)) :
    HasRate (fun n l => (reserve (Batch.fromArgs (X n l)) (Q n l)).size) 0 :=
  ((scale_rate 3 (inputCap_rate h)).add (const_rate 9)).mono
    (fun n l => reserve_bits (inputs n l).batch)

theorem last_size_rate (h : HasRate B 0)
    (inputs : ∀ n l, Inputs (X n l) (Q n l) (PC n l) (B n l)) :
    HasRate (fun n l => let t := Batch.fromArgs (X n l)
      (t.last (reserve t (Q n l))).size) 0 :=
  ((scale_rate 4 (inputCap_rate h)).add (const_rate 10)).mono
    (fun n l => last_bits (inputs n l).batch)

/-- A pointwise upper bound on the numerical volume suffices. The static
choice of image, placement, request indices and ports may all vary. -/
theorem cost_rate_separate (h : HasRate B 0) (time : HasRate H 0) (leaf : HasRate L 0)
    (v : HasRate V ρ)
    (inputs : ∀ n l, Inputs (X n l) (Q n l) (PC n l) (B n l))
    (heads : ∀ n l, UniformHead (mode n l) (Batch.fromArgs (X n l)) (Q n l) (P n l)
      (PC n l+87+2) (H n l) (L n l))
    (work : ∀ n l, volume (X n l).reps (X n l).arrivals (X n l).cap ≤ V n l) :
    HasRate (fun n l => FreshForest.cost (mode n l) (X n l) (P n l) (Q n l) (PC n l)) ρ :=
  (mul_zero_rate (v.mono work)
    (scale_rate 2 (fullUnit_rate (inputCap_rate h) time leaf))).mono
      (fun n l => cost_le_separate (inputs n l) (heads n l))

theorem cost_rate (h : HasRate B 0)
    (v : HasRate (fun n l => volume (X n l).reps (X n l).arrivals (X n l).cap) ρ)
    (inputs : ∀ n l, Inputs (X n l) (Q n l) (PC n l) (B n l))
    (heads : ∀ n l, UniformHead (mode n l) (Batch.fromArgs (X n l)) (Q n l) (P n l)
      (PC n l+87+2) (B n l) (B n l)) :
    HasRate (fun n l => FreshForest.cost (mode n l) (X n l) (P n l) (Q n l) (PC n l)) ρ :=
  (price_rate v h).mono (fun n l => cost_le (inputs n l) (heads n l))

end Family

#print axioms spaceCap
#print axioms allocation_le
#print axioms poly_rate
#print axioms spaceCap_size_rate
#print axioms unit_rate
#print axioms volume_rate
#print axioms advance_rate
#print axioms advance_size_rate
#print axioms tailPrice_rate
#print axioms reserve_rate
#print axioms bound_rate
#print axioms reserve_size_rate
#print axioms last_size_rate
#print axioms cost_rate_separate
#print axioms cost_rate

end CVPRelease.TreeTailRate
