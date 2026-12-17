import ExactCVP.ReleaseProjectionBits

/-!
# Integer updates of all projected columns and one extra target

Columns before the current cut are frozen. The diagonal inner product with the
original input column supplies the next common denominator. Quantities are
signed integers until their explicit conversion to rational output data.
-/
namespace CVPRelease.GramCore

abbrev Column (m : ℕ) := Fin m → ℤ
abbrev Data (m n : ℕ) := Fin n → Column m

variable {m n : ℕ}

def dot (v x : Column m) : ℤ := (List.ofFn fun r => v r * x r).foldr (· + ·) 0

def blend (d e l y v : ℤ) : ℤ := (e*y-l*v) / d

def project (d e : ℤ) (v x y : Column m) : Column m :=
  let l := dot v x
  fun r => blend d e l (y r) (v r)

structure Table (m n : ℕ) where
  denom : ℤ
  cols : Data m n
  target : Column m

def step (A : Data m n) (t : Column m) (i : Fin n) (s : Table m n) : Table m n :=
  let v := s.cols i
  let e := dot v (A i)
  ⟨e, fun j => if i < j then project s.denom e v (A j) (s.cols j) else s.cols j,
    project s.denom e v t s.target⟩

def run (A : Data m n) (t : Column m) : ℕ → Table m n
  | 0 => ⟨1,A,t⟩
  | k+1 =>
    let s := run A t k
    if h : k < n then step A t ⟨k,h⟩ s else s

def basis (A : Data m n) : Spec.Basis m n :=
  fun r j => RationalChart.Exact.integer (A j r)

def cast (t : Column m) := fun i => RationalChart.Exact.integer (t i)

theorem cast_eq (x : Column m) : cast x = fun i => (x i : ℚ) := by
  funext i
  exact RationalChart.Exact.integer_eq _

theorem basis_col (A : Data m n) (j : Fin n) : (basis A).col j = cast (A j) := rfl

theorem dot_eq (v x : Column m) : dot v x = ∑ i, v i * x i := by
  rw [dot, ← List.sum_eq_foldr, List.sum_ofFn]

theorem cast_dot (v x : Column m) :
    (dot v x : ℚ) = dotProduct (cast v) (cast x) := by
  simp [dot_eq, cast_eq, dotProduct]

theorem run_succ (A : Data m n) (t : Column m) (i : Fin n) :
    run A t (i.val+1) = step A t i (run A t i.val) := by
  rw [run,dite_eq_left i.isLt]

end CVPRelease.GramCore
