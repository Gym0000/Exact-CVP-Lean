import ExactCVP.ReleaseTinyArithmetic

/-! # Rational Gram–Schmidt and the two enumeration checks -/

namespace CVPRelease.Tiny

open Spec CVPBase

abbrev Table (m n : ℕ) := Fin n → Fin m → ℚ

variable {m n : ℕ} (A : Basis m n)

def col (j : Fin n) := fun r => A r j

def coordQ (g : Table m n) (i : Fin n) (v : Fin m → ℚ) :=
  divQ (dotQ (g i) v) (dotQ (g i) (g i))

def residual (g : Table m n) (j : Fin n) : Fin m → ℚ :=
  let coeffs := List.ofFn fun i => if i < j then coordQ g i (col A j) else zeroQ
  fun r => subQ (A r j) (sumQ fun i => mulQ (lookup zeroQ i.val coeffs) (g i r))

def readTable (xs : List (List ℚ)) : Table m n :=
  fun i r => lookup zeroQ r.val (lookup [] i.val xs)

/-- Retain the previous rows as data between successive projection steps. -/
def buildGS : ℕ → List (List ℚ)
  | 0 => []
  | k+1 =>
    let xs := buildGS k
    if h : k < n then
      let j : Fin n := ⟨k,h⟩
      let values := List.ofFn (residual A (readTable xs) j)
      List.ofFn fun (i : Fin n) => if i = j then values else lookup [] i.val xs
    else xs

def table : Table m n := readTable (buildGS A n)

theorem residual_eq (g : Table m n) (j : Fin n)
    (hg : ∀ i, i < j → g i = rationalGS A i) : residual A g j = rationalGS A j := by
  rw [rationalGS_eq_sub_sum A j]
  funext r
  simp only [residual, lookup_ofFn, subQ_eq, sumQ_eq, mulQ_eq, Pi.sub_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply]
  congr 1
  rw [show Finset.Iio j = Finset.univ.filter (· < j) by ext; simp, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i < j
  · rw [ite_eq_left h, hg i h, coordQ, divQ_eq, dotQ_eq, dotQ_eq, hg i h, ite_eq_left h]
    rfl
  · rw [ite_eq_right h, ite_eq_right h, zeroQ_eq, zero_mul]

theorem buildGS_eq (k : ℕ) (hk : k ≤ n) (i : Fin n) (hi : i.val < k) :
    readTable (m := m) (buildGS A k) i = rationalGS A i := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    let j : Fin n := ⟨k,hk⟩
    funext r
    rw [buildGS, dite_eq_left (show k < n from hk)]
    by_cases he : i = j
    · subst i
      have e := residual_eq A (readTable (buildGS A k)) j (fun l hl => ih (by omega) l hl)
      simp only [readTable, lookup_ofFn, ite_eq_left (show j = ⟨k,hk⟩ from rfl)]
      exact congrFun e r
    · have e := ih (by omega) i (by have : i.val ≠ k := fun e => he (Fin.ext e); omega)
      unfold j at he
      simp only [readTable, lookup_ofFn, ite_eq_right he]
      exact congrFun e r

theorem table_eq : table A = rationalGS A :=
  funext fun i => buildGS_eq A n le_rfl i i.isLt

theorem coordQ_eq (i : Fin n) (v : Fin m → ℚ) :
    coordQ (table A) i v = gsCoordinate A i v := by
  rw [coordQ, table_eq, divQ_eq, dotQ_eq, dotQ_eq]
  rfl

def lengths (g : Table m n) := tab zeroQ fun i => dotQ (g i) (g i)

theorem lengths_eq : lengths (table A) = gsLengthSq A := by
  funext i
  rw [lengths, tab_eq, table_eq, dotQ_eq]
  rfl

def independent (g : Table m n) : Bool :=
  let w := lengths g
  (List.finRange n).all fun i => decide (zeroQ < w i)

def adjacent (g : Table m n) : Bool :=
  let w := lengths g
  (List.finRange n).all fun i => (List.finRange n).all fun j =>
    if j.val = i.val + 1 then decide (w i ≤ mulQ (integerQ 2) (w j)) else true

def checked (g : Table m n) : Bool := independent g && adjacent g

theorem independent_iff : independent (table A) = true ↔ LinearIndependent ℚ A.col := by
  simp only [independent, lengths_eq, List.all_eq_true, List.mem_finRange, forall_const,
    decide_eq_true_eq, zeroQ_eq, linearIndependent_iff_gsLengthSq_pos]

theorem adjacent_iff : adjacent (table A) = true ↔ CVP.SmallRank.Adjacent A := by
  simp [adjacent, lengths_eq, mulQ_eq, integerQ_eq, CVP.SmallRank.Adjacent, imp_iff_not_or]

theorem checked_iff :
    checked (table A) = true ↔ LinearIndependent ℚ A.col ∧ CVP.SmallRank.Adjacent A := by
  rw [checked, Bool.and_eq_true, independent_iff, adjacent_iff]

#print axioms table
#print axioms checked

end CVPRelease.Tiny


