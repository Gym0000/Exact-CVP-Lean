import ExactCVP.ReleaseTinyPass

/-!
# Deterministic LLL on public input data

Take the first adjacent failure in exactly the library order. The pass
budget uses a sum of binary widths, and replay with the larger budget
preserves every field of the returned state.
-/

namespace CVPRelease.Tiny

open Spec CVPBase

variable {m n : ℕ} (A : Basis m n)

def fails (g : Table m n) (i j : Fin n) : Bool :=
  let x := dotQ (g i) (g i)
  let y := dotQ (g j) (g j)
  let c := coordQ g i (col A j)
  decide (addQ y (mulQ (mulQ c c) x) < mulQ (fraction 3 4) x)

theorem fails_iff (i j : Fin n) :
    fails A (table A) i j = true ↔
    gsLengthSq A j + gsCoeff A i j ^ 2 * gsLengthSq A i < 3 / 4 * gsLengthSq A i := by
  simp only [fails, decide_eq_true_eq, addQ_eq, mulQ_eq, coordQ, divQ_eq, dotQ_eq, table_eq,
    fraction_eq, Rat.mkRat_eq_div, Int.cast_ofNat, Nat.cast_ofNat, sq]
  rfl

def scan (g : Table m n) : ℕ → ℕ → Option (Fin n × Fin n)
  | 0, _ => none
  | r+1, k =>
    if h : k+1 < n then
      let i : Fin n := ⟨k,Nat.lt_of_succ_lt h⟩
      let j : Fin n := ⟨k+1,h⟩
      if fails A g i j then some (i,j) else scan g r (k+1)
    else none

theorem scan_none (h : firstLovaszFailure A = none) (r k : ℕ) :
    scan A (table A) r k = none := by
  have hl := (firstLovaszFailure_eq_none_iff A).mp h
  induction r generalizing k with
  | zero => rfl
  | succ r ih =>
    rw [scan]
    split
    · rename_i hk
      rw [ite_eq_right (mt (fails_iff A _ _).mp (not_lt.mpr (hl _ _ rfl)))]
      exact ih _
    · rfl

theorem scan_some {a b : Fin n} (h : firstLovaszFailure A = some (a,b))
    (r k : ℕ) (hk : k ≤ a.val) (hr : a.val < k+r) :
    scan A (table A) r k = some (a,b) := by
  obtain ⟨hab, bad, earlier⟩ := firstLovaszFailure_spec A h
  induction r generalizing k with
  | zero => omega
  | succ r ih =>
    have hlt : k+1 < n := by omega
    let i : Fin n := ⟨k,Nat.lt_of_succ_lt hlt⟩
    let j : Fin n := ⟨k+1,hlt⟩
    rw [scan, dite_eq_left hlt]
    by_cases he : k = a.val
    · have hi : i = a := Fin.ext he
      have hj : j = b := Fin.ext (by dsimp [j]; omega)
      have hf : fails A (table A) i j = true := hi.symm ▸ hj.symm ▸ (fails_iff A a b).mpr bad
      rw [ite_eq_left hf]
      exact congrArg some (Prod.ext hi hj)
    · have hi : i < a := Nat.lt_of_le_of_ne hk he
      have hf := mt (fails_iff A i j).mp (not_lt.mpr (earlier i j rfl hi))
      rw [ite_eq_right hf]
      exact ih (k+1) (by omega) (by omega)

theorem scan_eq : scan A (table A) n 0 = firstLovaszFailure A := by
  cases h : firstLovaszFailure A with
  | none => exact scan_none A h n 0
  | some p =>
    obtain ⟨a,b⟩ := p
    exact scan_some A h n 0 (Nat.zero_le _) (by omega)

def passes : ℕ → LLLState m n → Option (LLLState m n)
  | 0, _ => none
  | k+1, s =>
    let v := reduceState s
    match scan v.basis (table v.basis) n 0 with
    | none => some v
    | some (i,j) => passes k (exchange v i j)

theorem passes_eq (k : ℕ) (s : LLLState m n) : passes k s = lllLoop k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [passes, reduceState_eq, scan_eq, exchange_eq, ih, lllLoop]
    cases firstLovaszFailure s.reduce.basis <;> rfl

def sumN (f : Fin n → ℕ) := (List.ofFn f).foldr (· + ·) 0

theorem sumN_eq (f : Fin n → ℕ) : sumN f = ∑ i, f i := by
  rw [sumN, ← List.sum_eq_foldr, List.sum_ofFn]

def widthSum : ℕ :=
  sumN fun i => sumN fun j => (A i j).num.natAbs.log2 + 1 + ((A i j).den.log2 + 1)

def budget : ℕ := 3 * (((2 * widthSum A + 1) * (m * n + 1)) * n * n + 1)

theorem fuel_le : lllFuel A ≤ budget A := by
  have le (i : Fin m) (j : Fin n) :
      (A i j).num.natAbs.size + (A i j).den.size ≤ widthSum A := by
    simp only [widthSum, sumN_eq]
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
    exact Nat.add_le_add (Nat.size_le.mpr Nat.lt_log2_self) (Nat.size_le.mpr Nat.lt_log2_self)
  exact lllFuel_le_of_size A (widthSum A) (fun i j => (Nat.le_add_right _ _).trans (le i j))
    (fun i j => (Nat.le_add_left _ _).trans (le i j))

/-- Reject dependent columns, including a nonempty presentation in zero rows. -/
def reduce : Option (LLLState m n) :=
  if independent (table A) then passes (budget A) (start A) else none

/-- Equality of options and full states, even on invalid inputs. -/
theorem reduce_eq : reduce A = lll A := by
  rw [reduce, start_eq, passes_eq]
  by_cases h : LinearIndependent ℚ A.col
  · obtain ⟨s, hs, _, _, hf⟩ := lll_success A h
    rw [ite_eq_left ((independent_iff A).mpr h), lll_exact_fuel A hs,
      ite_eq_left (hf.trans_le (fuel_le A)), hs]
  · rw [ite_eq_right (mt (independent_iff A).mp h), (lll_eq_none_iff A).mpr h]

#print axioms reduce
#print axioms reduce_eq

end CVPRelease.Tiny

