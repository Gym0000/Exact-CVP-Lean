import ExactCVP.ReleaseLinkRateBasic

/-!
# From a journal potential to a uniform call price

The reserve uses a bound on the number of slots and a separate bound on
their *total* destination width. Only the loop control widths are multiplied
by the slot count. The return PC includes the entire compiled text.
-/

namespace CVPRelease.LinkRate

open CVP.Parameters LinftySVP.Algorithm Guest Simulation

variable {B pc len T J W : Cost} {r b p : ℝ}

/-- The header at zero is journaled even for the empty tagged buffer. -/
theorem logBits_range_le (B len : ℕ) :
    logBits B (List.range (len+1)) ≤ (len+1) * (addressBits B + addressBits len + 2) := by
  rw [← Clear.physicalBits_logBits, List.length_range, Clear.physicalBits]
  calc
    _ ≤ ∑ _i ∈ Finset.range (len+1), (addressBits B + addressBits len + 2) := by
      apply Finset.sum_le_sum
      intro i hi
      have lt := Finset.mem_range.mp hi
      have atIndex : (List.range (len+1))[i]? = some i := by
        rw [List.getElem?_eq_getElem (by simpa only [List.length_range] using lt),
          List.getElem_range]
      rw [Clear.dest, atIndex, Option.getD_some]
      have h : addressBits i ≤ addressBits len := Nat.size_le_size (Nat.le_of_lt_succ lt)
      have := Heap.data_bits_le B i
      omega
    _ = _ := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

theorem logBits_range_rate (hr : 0 ≤ r) (hb : HasRate B b) (hl : HasRate len r) :
    HasRate (fun n L => logBits (B n L) (List.range (len n L + 1))) r :=
  (mul_zero_rate (succ_rate hr hl)
    (((addressBits_rate hb).add (addressBits_rate hl)).add (const_rate 2))).mono
      (fun _ _ => logBits_range_le ..)

/-- Includes both the initial buffer and the extra observation in a trial. -/
def capacity (len T : ℕ) := len + 1 + (T + 1)

theorem capacity_rate (hr : 0 ≤ r) (hl : HasRate len r) (ht : HasRate T r) :
    HasRate (fun n L => capacity (len n L) (T n L)) r :=
  (succ_rate hr hl).add (succ_rate hr ht)

/-- Width of the actual return target, also valid for a moving placement. -/
theorem boundary_bits_rate (hp : HasRate pc p) (size : ℕ) :
    HasRate (fun n L => addressBits (boundary (pc n L) size)) 0 :=
  addressBits_rate ((hp.raise (le_max_left p 0)).add
    ((const_rate (stride * size)).raise (le_max_right p 0)))

theorem return_jump_rate (hp : HasRate pc p) (G : Program) :
    HasRate (fun n L => 10 + addressBits (boundary (pc n L) G.length)) 0 :=
  (const_rate 10).add (boundary_bits_rate hp _)

theorem price_rate (hb : HasRate B b) (hp : HasRate pc p) (hj : HasRate J r) (size : ℕ) :
    HasRate (fun n L => price (B n L) (pc n L) size (J n L)) 0 :=
  scale_rate 4096 (((constant_one.add (addressBits_rate hb)).add
    (boundary_bits_rate hp size)).add (addressBits_rate hj))

theorem allowance_rate (hr : 0 ≤ r) (hb : HasRate B b) (hp : HasRate pc p)
    (hl : HasRate len r) (ht : HasRate T r) (G : Program) :
    HasRate (fun n L => Invoke.allowance (B n L) (pc n L) G.length (T n L)
      (List.range (len n L + 1))) r := by
  simp only [Invoke.allowance, List.length_range]
  exact ((logBits_range_rate hr hb hl).add (scale_rate 64 ht)).add
    (mul_zero_rate (succ_rate hr ht) (price_rate hb hp (capacity_rate hr hl ht) _))

/-- The largest cleanup budget for these slot and potential bounds. -/
def eraseBound (B pc slots potential : ℕ) : ℕ :=
  200 * ((slots + 1) * Clear.scale B slots pc + potential)

theorem budget_le {xs : List ℕ} {slots potential : ℕ} (B pc : ℕ)
    (hl : xs.length ≤ slots) (hw : logBits B xs ≤ potential) :
    Clear.budget B pc xs ≤ eraseBound B pc slots potential := by
  have h : addressBits xs.length ≤ addressBits slots := Nat.size_le_size hl
  unfold Clear.budget eraseBound Clear.scale
  exact Nat.mul_le_mul_left _ (Nat.add_le_add
    (Nat.mul_le_mul (Nat.succ_le_succ hl) (by omega)) hw)

theorem eraseBound_rate (hr : 0 ≤ r) (hb : HasRate B b) (hp : HasRate pc p)
    (hj : HasRate J r) (hw : HasRate W r) :
    HasRate (fun n L => eraseBound (B n L) (pc n L) (J n L) (W n L)) r :=
  scale_rate 200 ((mul_zero_rate (succ_rate hr hj)
    (((constant_one.add (addressBits_rate hb)).add (addressBits_rate hj)).add
      (addressBits_rate hp))).add hw)

/-- Arbitrary journals, including repeated writes to unbounded addresses. -/
theorem budget_rate {xs : ℕ → ℕ → List ℕ} (hr : 0 ≤ r) (hb : HasRate B b)
    (hp : HasRate pc p) (hj : HasRate J r) (hw : HasRate W r)
    (hl : ∀ n L, (xs n L).length ≤ J n L)
    (hu : ∀ n L, logBits (B n L) (xs n L) ≤ W n L) :
    HasRate (fun n L => Clear.budget (B n L) (pc n L) (xs n L)) r :=
  (eraseBound_rate hr hb hp hj hw).mono (fun n L => budget_le _ _ (hl n L) (hu n L))

/-- Full invocation and cleanup from an arbitrary entry journal. -/
def reserve (B pc size T : ℕ) (xs : List ℕ) : ℕ :=
  let A := Invoke.allowance B pc size T xs
  A + eraseBound B (boundary pc size) (xs.length + (T+1)) A

/-- A uniform price independent of the input contents and guest path. -/
def callFee (B pc size len T : ℕ) : ℕ :=
  reserve B pc size T (List.range (len+1))

theorem callFee_rate (hr : 0 ≤ r) (hb : HasRate B b) (hp : HasRate pc p)
    (hl : HasRate len r) (ht : HasRate T r) (G : Program) :
    HasRate (fun n L => callFee (B n L) (pc n L) G.length (len n L) (T n L)) r := by
  have ha := allowance_rate hr hb hp hl ht G
  have target : HasRate (fun n L => boundary (pc n L) G.length) (max p 0) :=
    (hp.raise (le_max_left ..)).add ((const_rate _).raise (le_max_right ..))
  simp only [callFee, reserve, List.length_range]
  exact ha.add (eraseBound_rate hr hb target (capacity_rate hr hl ht) ha)

/-- The logical observation bound already fits inside the charged price. -/
theorem ticks_le_allowance (B pc size T : ℕ) (xs : List ℕ) :
    stride * (T+1) ≤ Invoke.allowance B pc size T xs := by
  have unit : stride ≤ price B pc size (xs.length + (T+1)) := by
    unfold price stride
    omega
  rw [Nat.mul_comm]
  exact (Nat.mul_le_mul_left _ unit).trans (Nat.le_add_left ..)

end CVPRelease.LinkRate
