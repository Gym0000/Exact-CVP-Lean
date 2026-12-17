/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Lattice.GSCache
public import CVPBase.Lattice.SizeReduction

/-!
# Size reduction using stored coordinates

After subtracting an integer multiple of column j, each earlier weight i
changes by that multiple of the stored coefficient (i,j). This identity
holds even if direction i is zero. The loop only needs weights below j
at the next step. Both the vector and every integer correction are retained.
-/

public section

namespace CVPBase
open scoped Matrix

variable {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ}

private theorem read_ofFn {α : Type*} {k : ℕ} (f : Fin k → α) (i : Fin k) :
    (Vector.ofFn f)[i] = f i := by
  rw [Fin.getElem_fin, Vector.getElem_ofFn]

/-- The coordinate update used at earlier indices, including zero directions. -/
theorem gsCoordinate_sub_column (A : Matrix (Fin m) (Fin n) ℚ)
    (i j : Fin n) (x : Fin m → ℚ) (a : ℤ) :
    gsCoordinate A i (x - a • A.col j) = gsCoordinate A i x - a * gsCoeff A i j := by
  rw [gsCoeff, gsCoordinate, gsCoordinate, gsCoordinate, dotProduct_sub,
    ← Int.cast_smul_eq_zsmul ℚ, dotProduct_smul, smul_eq_mul, sub_div, mul_div_assoc]

namespace GSCache

private def loop (c : GSCache A) : (k : ℕ) → k ≤ n → Vector ℚ m → Vector ℚ n →
    Vector ℚ m × Vector ℤ n
  | 0, _, v, _ => (v, Vector.replicate n 0)
  | k + 1, h, v, w =>
    let j : Fin n := ⟨k, h⟩
    let a := round w[j]
    let y := Vector.ofFn fun r : Fin m => v[r] - (a : ℚ) * A r j
    let u := Vector.ofFn fun i : Fin n => w[i] - (a : ℚ) * c.coeff i j
    let rest := loop c k (Nat.le_of_lt h) y u
    (rest.1, rest.2.set k a h)

private theorem loop_spec (A : Matrix (Fin m) (Fin n) ℚ)
    (k : ℕ) (hk : k ≤ n) (v : Vector ℚ m) (w : Vector ℚ n) (x : Fin m → ℚ)
    (hv : ∀ i : Fin m, v[i] = x i) (hw : ∀ i : Fin n, i.val < k → w[i] = gsCoordinate A i x) :
    let r := (gsCache A).loop k hk v w
    let y := reduceByPrefix A k hk x
    (∀ i : Fin m, r.1[i] = y.1 i) ∧ ∀ i : Fin n, r.2[i] = y.2 i := by
  induction k generalizing v w x with
  | zero =>
    refine ⟨hv, fun i => ?_⟩
    simp [loop, reduceByPrefix]
  | succ k ih =>
    let j : Fin n := ⟨k, hk⟩
    let a := round (gsCoordinate A j x)
    let y := x - a • A.col j
    let u := Vector.ofFn fun r : Fin m => v[r] - (a : ℚ) * A r j
    let z := Vector.ofFn fun i : Fin n => w[i] - (a : ℚ) * (gsCache A).coeff i j
    have hu (r : Fin m) : u[r] = y r := by
      rw [show u = _ from rfl, read_ofFn, hv]
      simp [y]
    have hz (i : Fin n) (hi : i.val < k) : z[i] = gsCoordinate A i y := by
      rw [show z = _ from rfl, read_ofFn, hw i (by omega), gsCache_coeff,
        ite_eq_left (show i < j from hi), gsCoordinate_sub_column]
    obtain ⟨hvec, hcert⟩ := ih (Nat.le_of_lt hk) u z y hu hz
    let sub := (gsCache A).loop k (Nat.le_of_lt hk) u z
    let out := reduceByPrefix A k (Nat.le_of_lt hk) y
    have supported := (reduceByPrefix_spec A k (Nat.le_of_lt hk) y).2.1
    rw [loop, hw ⟨k, hk⟩ (Nat.lt_succ_self k), reduceByPrefix]
    refine ⟨hvec, fun i => ?_⟩
    change (sub.2.set k a hk)[i] = (out.2 + Pi.single j a : Fin n → ℤ) i
    rw [Pi.add_apply]
    by_cases he : i = j
    · subst i
      rw [Pi.single_eq_same, show out.2 j = 0 from supported j le_rfl, zero_add]
      exact Vector.getElem_set_self hk
    · rw [Pi.single_eq_of_ne he, add_zero, Fin.getElem_fin, Vector.getElem_set_ne hk i.isLt
        (show k ≠ i.val from fun e => he (Fin.ext e.symm))]
      exact hcert i

/-- Reduce one input column using its cached weights. The second vector is the
integer correction in the original column coordinates. -/
def reduceColumn (c : GSCache A) (j : Fin n) : Vector ℚ m × Vector ℤ n :=
  c.loop j.val j.isLt.le (Vector.ofFn (A.col j)) c.coefficients[j]

/-- Reduce an arbitrary vector using the stored directions and squared lengths. -/
def reduceVector (c : GSCache A) (k : ℕ) (hk : k ≤ n) (x : Fin m → ℚ) :
    Vector ℚ m × Vector ℤ n :=
  let w := Vector.ofFn fun i : Fin n => (c.col i ⬝ᵥ x) / c.lengths[i]
  c.loop k hk (Vector.ofFn x) w

/-- The two vectors agree entrywise with both components of the functional specification. -/
theorem reduceColumn_spec (A : Matrix (Fin m) (Fin n) ℚ) (j : Fin n) :
    let r := (gsCache A).reduceColumn j
    let y := reduceByPrefix A j.val j.isLt.le (A.col j)
    (∀ i : Fin m, r.1[i] = y.1 i) ∧ ∀ i : Fin n, r.2[i] = y.2 i := by
  refine loop_spec A _ _ _ _ _ (read_ofFn (A.col j)) fun i hi => ?_
  exact (gsCache_coeff A i j).trans (ite_eq_left (show i < j from hi))

/-- Cached reduction of an external vector also gives the specified integer certificate. -/
theorem reduceVector_spec (A : Matrix (Fin m) (Fin n) ℚ) (k : ℕ) (hk : k ≤ n) (x : Fin m → ℚ) :
    let r := (gsCache A).reduceVector k hk x
    let y := reduceByPrefix A k hk x
    (∀ i : Fin m, r.1[i] = y.1 i) ∧ ∀ i : Fin n, r.2[i] = y.2 i := by
  unfold reduceVector
  refine loop_spec A _ _ _ _ _ (read_ofFn x) fun i _ => ?_
  rw [read_ofFn, gsCache_col, gsCache_length]
  rfl

/-- Materialize all output columns and their certificates from a single shared cache. -/
def reduceAll (c : GSCache A) : Vector (Vector ℚ m × Vector ℤ n) n :=
  Vector.ofFn c.reduceColumn

end GSCache

/-- A complete reduction with a materialized integer certificate for every output column.
Bind the result once before reading multiple entries. -/
def sizeReduceData (A : Matrix (Fin m) (Fin n) ℚ) :
    Vector (Vector ℚ m × Vector ℤ n) n :=
  (gsCache A).reduceAll

variable (A)

/-- The cache implements the original matrix-valued specification exactly. -/
theorem sizeReduceData_matrix :
    (Matrix.of fun i j => (sizeReduceData A)[j].1[i]) = sizeReduce A := by
  ext i j
  rw [Matrix.of_apply, sizeReduceData, GSCache.reduceAll, read_ofFn]
  exact (GSCache.reduceColumn_spec A j).1 i

/-- The materialized correction coefficients are those of the original descending recurrence. -/
theorem sizeReduceData_coeff (j i : Fin n) :
    (sizeReduceData A)[j].2[i] = (reduceByPrefix A j.val j.isLt.le (A.col j)).2 i := by
  rw [sizeReduceData, GSCache.reduceAll, read_ofFn]
  exact (GSCache.reduceColumn_spec A j).2 i

/-- Every returned certificate witnesses subtraction in the original lattice,
vanishes outside the prefix, and bounds the coordinates of this very output. -/
theorem sizeReduceData_certificate (j : Fin n) :
    let r := (sizeReduceData A)[j]
    let x := fun i : Fin m => r.1[i]
    let z := fun i : Fin n => r.2[i]
    A.col j - x = latticeMap A z ∧ (∀ i : Fin n, j ≤ i → z i = 0) ∧
      ∀ i : Fin n, i < j → |gsCoordinate A i x| ≤ 1 / 2 := by
  have hx : (fun i : Fin m => (sizeReduceData A)[j].1[i]) =
      (reduceByPrefix A j.val j.isLt.le (A.col j)).1 := by
    funext i
    rw [sizeReduceData, GSCache.reduceAll, read_ofFn]
    exact (GSCache.reduceColumn_spec A j).1 i
  dsimp only
  simp only [hx, sizeReduceData_coeff]
  exact reduceByPrefix_spec A j.val j.isLt.le (A.col j)

end CVPBase
