import ExactCVP.ReleaseTinySelect

/-!
# Reverse enumeration with a visit counter

Each recursive call accounts for its own node and adds the counters of its
children. The counter includes both the empty suffix and complete vectors.
-/

namespace CVPRelease.Tiny

open Spec CVPBase
open CVP.SmallRank (Adjacent triangular localRadius enumerateWith solveWith later)

variable {m n : ℕ} (A : Basis m n) (t : Fin m → ℚ)

def window (k : ℕ) := Nat.pow 2 (k / 2)

def branches (k : ℕ) := 2 * window k + 1

def leafCount : ℕ → ℕ
  | 0 => 1
  | k+1 => branches k * leafCount k

def nodeCount : ℕ → ℕ
  | 0 => 1
  | k+1 => 1 + branches k * nodeCount k

theorem leafCount_eq (k : ℕ) :
    leafCount k = ∏ j ∈ Finset.range k, (2 * 2^(j/2) + 1) := by
  induction k with
  | zero => simp [leafCount]
  | succ k ih =>
    rw [leafCount, ih, Finset.prod_range_succ, Nat.mul_comm]
    rfl

def center (g : Table m n) (i : Fin n) (z : Coeff n) : ℚ :=
  subQ (coordQ g i t) (sumQ fun j =>
    if i < j then mulQ (integerQ (z j)) (coordQ g i (col A j)) else zeroQ)

structure Search (n : ℕ) where
  leaves : List (Coeff n)
  visits : ℕ

def explore (g : Table m n) : ℕ → Coeff n → Search n
  | 0, z => ⟨[z], 1⟩
  | k+1, z =>
    if h : k < n then
      let i : Fin n := ⟨k,h⟩
      let a := roundQ (center A t g i z)
      let children := (List.range (branches k)).map fun (r : ℕ) =>
        explore g k (Function.update z i (a + (r : ℤ) - window k))
      ⟨children.flatMap Search.leaves,
        1 + (children.map Search.visits).foldr (· + ·) 0⟩
    else ⟨[], 1⟩

/-- Exact count of calls, for any table and any fixed suffix. -/
theorem visits_eq (g : Table m n) (k : ℕ) (hk : k ≤ n) (z : Coeff n) :
    (explore A t g k z).visits = nodeCount k := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    rw [explore, dite_eq_left (show k < n from hk)]
    simp only [List.map_map, Function.comp_def, ih (by omega), ← List.sum_eq_foldr,
      List.map_const', List.sum_const_nat, List.length_range, nodeCount]

variable (hc : LinearIndependent ℚ A.col) (adj : Adjacent A)

theorem center_eq (i : Fin n) (z : Coeff n) :
    center A t (table A) i z = (triangular A t hc adj).center i z := by
  simp only [center, subQ_eq, coordQ_eq, sumQ_eq, mulQ_eq, integerQ_eq, zeroQ_eq]
  rfl

theorem explore_eq (k : ℕ) (z : Coeff n) :
    (explore A t (table A) k z).leaves =
      enumerateWith (triangular A t hc adj) localRadius k z := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    rw [explore, enumerateWith]
    by_cases h : k < n
    · simp only [dite_eq_left h, List.flatMap_map, roundQ_eq, center_eq A t hc adj, ih]
      rfl
    · rw [dite_eq_right h, dite_eq_right h]

/-- Exact agreement with the imported solver includes its order at ties. -/
theorem pick_explore_eq :
    pick A t (explore A t (table A) n (fun _ => 0)).leaves =
      solveWith (triangular A t hc adj) A t localRadius := by
  rw [explore_eq A t hc adj, solveWith]
  change pick A t (enumerateWith _ localRadius n 0) = _
  cases enumerateWith (triangular A t hc adj) localRadius n 0 with
  | nil => rfl
  | cons a xs => exact pick_cons A t a xs

#print axioms explore
#print axioms nodeCount
#print axioms leafCount
#print axioms pick_explore_eq

end CVPRelease.Tiny

