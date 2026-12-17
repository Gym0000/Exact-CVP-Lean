import ExactCVP.ReleaseTrialAggregateBill

/-!
# Two budgets for a moving frontier

Only the size of the cumulative allocation allowance enters the time
polynomial. A prefix may use strictly less than either allowance and may
return a smaller cursor. The initial parameter is a bound in bits.
-/

namespace CVPRelease.TrialAggregate

open CVP.Parameters (Cost Schedule HasRate Fits alpha)
open LinkRate (scale_rate const_rate mul_zero_rate)
open CursorBound (W)
open TrialFold (Fees fee)
open TurnTable (Request)
open Finset (range)

/-- The polynomial factor at a given binary width. -/
def factor (s d width : ℕ) := Nat.pow (s + width + 1) d

theorem factor_mono (s d : ℕ) : Monotone (factor s d) := by
  intro a b le
  exact Nat.pow_le_pow_left (by omega) d

theorem partial_le {N K i : ℕ} {w : ℕ → ℕ}
    (h : ∑ j ∈ range N, w j ≤ K) (hi : i ≤ N) : ∑ j ∈ range i, w j ≤ K :=
  (Finset.sum_le_sum_of_subset (Finset.range_mono hi)).trans h

/-- The numerical allowance K and time allowance M are unrelated. Actual
weights w and v can differ even between copies of the same descriptor. -/
theorem two_budgets {N d e s a K M : ℕ} {F w v charge : ℕ → ℕ}
    (start : (F 0).size ≤ a)
    (room : ∑ i ∈ range N, w i ≤ K) (pay : ∑ i ∈ range N, v i ≤ M)
    (allocate : ∀ i < N, F (i+1) ≤ F i + w i * factor s d (F i).size)
    (localCost : ∀ i < N, charge i ≤ v i * factor s e (F i).size) :
    let B := W d s a K.size
    ∀ i ≤ N,
      F i ≤ F 0 + (∑ j ∈ range i, w j) * factor s d B ∧
      (F i).size ≤ B ∧
      (∑ j ∈ range i, charge j) ≤ (∑ j ∈ range i, v j) * factor s e B ∧
      (∑ j ∈ range i, charge j) ≤ M * factor s e B := by
  intro B i hi
  have bound := CursorBound.core N d s (F 0) K a K.size F w
    (Nat.size_le.mp start) (Nat.lt_size_self K) le_rfl room allocate
  have cost : (∑ j ∈ range i, charge j) ≤ (∑ j ∈ range i, v j) * factor s e B := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    have lt := (Finset.mem_range.mp hj).trans_le hi
    exact (localCost j lt).trans
      (Nat.mul_le_mul_left _ (factor_mono s e (bound j lt.le).2))
  exact ⟨(bound i hi).1, (bound i hi).2, cost,
    cost.trans (Nat.mul_le_mul_right _ (partial_le pay hi))⟩

/-- Index the chronological list and its single close step. This is a
proof index, with no scan of a RAM table in the implementation. -/
def allowance (rs : List Request) (b : Fees) (i : ℕ) :=
  if hi : i < rs.length then fee b rs[i] else b.done

def total (rs : List Request) (b : Fees) :=
  rs.foldr (fun r k => fee b r + k) b.done

theorem total_eq (rs : List Request) (b : Fees) : total rs b = (rs.map (fee b)).sum + b.done := by
  induction rs with
  | nil => simp [total]
  | cons r rs ih =>
    change fee b r + total rs b = _
    rw [ih, List.map_cons, List.sum_cons, Nat.add_assoc]

theorem total_cons (r : Request) (rs : List Request) (b : Fees) :
    total (r :: rs) b = fee b r + total rs b := rfl

theorem sum_allowance (rs : List Request) (b : Fees) :
    ∑ i ∈ range (rs.length+1), allowance rs b i = total rs b := by
  induction rs with
  | nil => simp [allowance, total]
  | cons r rs ih =>
    have tail (i : ℕ) : allowance (r :: rs) b (i+1) = allowance rs b i := by
      simp [allowance]
    rw [List.length_cons, Finset.sum_range_succ', total_cons]
    simp only [tail, ih]
    rw [Nat.add_comm]
    rfl

theorem sum_weights {rs : List Request} {b : Fees} {w : ℕ → ℕ}
    (h : ∀ i < rs.length + 1, w i ≤ allowance rs b i) :
    ∑ i ∈ range (rs.length + 1), w i ≤ total rs b := by
  rw [← sum_allowance]
  exact Finset.sum_le_sum fun i hi => h i (Finset.mem_range.mp hi)

/-- Two price tables on the same requests and independent fixed degrees. -/
structure Policy where
  alloc : Tariff
  price : Tariff
  offset : Cost
  d : ℕ
  e : ℕ

structure Valid (c : Schedule) (q : Policy) : Prop where
  space : FiniteRates q.alloc
  time : Timed c q.price
  offset : HasRate q.offset 0

/-- The entry width I is in bits. No numerical bound on the initial
address needs to have rate zero. -/
def width (c : Schedule) (q : Policy) (I : Cost) : Cost := fun n L =>
  W q.d (q.offset n L) (I n L) (DenomRAM.addrLen (envelope c q.alloc n L))

theorem addr_eq (x : ℕ) : DenomRAM.addrLen x = x.size := DenomRAM.addrLen_eq x

theorem width_eq (c : Schedule) (q : Policy) (I : Cost) (n L : ℕ) :
    width c q I n L = W q.d (q.offset n L) (I n L) (envelope c q.alloc n L).size := by
  rw [width, addr_eq]

def price (c : Schedule) (q : Policy) (I : Cost) : Cost := fun n L =>
  envelope c q.price n L * factor (q.offset n L) q.e (width c q I n L)

def growth (c : Schedule) (q : Policy) (I : Cost) : Cost := fun n L =>
  envelope c q.alloc n L * factor (q.offset n L) q.d (width c q I n L)

variable {c : Schedule} {ρ δ : ℝ} {q : Policy} {I J : Cost}

theorem W_rate (d : ℕ) {b : Cost} (hs : HasRate J 0) (hi : HasRate I 0)
    (hb : HasRate b 0) : HasRate (fun n L => W d (J n L) (I n L) (b n L)) 0 := by
  have base := ((((hi.add hb).add hs).add (const_rate d)).add (const_rate 8))
  exact scale_rate 16 (mul_zero_rate base base)

theorem factor_rate (e : ℕ) (hs : HasRate J 0) (hi : HasRate I 0) :
    HasRate (fun n L => factor (J n L) e (I n L)) 0 :=
  SvcRate.pow_rate ((hs.add hi).add (const_rate 1)) e

theorem Valid.width_rate (v : Valid c q) (fit : Fits c ρ δ) (hi : HasRate I 0) :
    HasRate (width c q I) 0 := by
  obtain ⟨_,h⟩ := v.space.rate fit
  unfold width
  simp only [addr_eq]
  exact W_rate q.d v.offset hi (FinishRate.size_rate h)

theorem Valid.price_rate (v : Valid c q) (fit : Fits c ρ δ) (hi : HasRate I 0) :
    HasRate (price c q I) (1 - alpha c) :=
  mul_zero_rate (v.time.rate fit) (factor_rate q.e v.offset (v.width_rate fit hi))

theorem Valid.growth_rate (v : Valid c q) (fit : Fits c ρ δ) (hi : HasRate I 0) :
    ∃ r, HasRate (growth c q I) r := by
  obtain ⟨r,h⟩ := v.space.rate fit
  exact ⟨r, mul_zero_rate h (factor_rate q.d v.offset (v.width_rate fit hi))⟩

#print axioms factor
#print axioms factor_mono
#print axioms partial_le
#print axioms total_cons
#print axioms total_eq
#print axioms sum_weights
#print axioms addr_eq
#print axioms width_eq
#print axioms W_rate
#print axioms factor_rate
#print axioms two_budgets
#print axioms allowance
#print axioms total
#print axioms sum_allowance
#print axioms width
#print axioms price
#print axioms growth
#print axioms Valid.width_rate
#print axioms Valid.price_rate
#print axioms Valid.growth_rate

end CVPRelease.TrialAggregate
