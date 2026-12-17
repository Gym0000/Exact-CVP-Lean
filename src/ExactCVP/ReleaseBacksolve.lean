import ExactCVP.ReleaseGramCore

/-!
# One reverse integer loop for reduction and small-rank enumeration

Read the signed integer cache one row at a time. The denominator is
the diagonal entry of that very row. A strided target may be another
column of the cache. All coefficients start at zero, including the
unvisited suffix. Offsets are integer displacements after rounding.
-/
namespace CVPRelease.Backsolve

abbrev Vec (n : ℕ) := Fin n → ℤ
abbrev Table (n : ℕ) := Fin n → Vec n

variable {n : ℕ} (A : Table n) (b offset : Vec n)

def nearest (z d : ℤ) := (2*z + d) / (2*d)

def term (i : Fin n) (v : Vec n) : ℤ :=
  nearest (b i - GramCore.dot (A i) v) (A i i) + offset i

def write (i : Fin n) (v : Vec n) : Vec n :=
  fun j => if j = i then term A b offset i v else v j

def loop : ℕ → Vec n → Vec n
  | 0, v => v
  | k+1, v =>
    if h : k < n then loop k (write A b offset ⟨k,h⟩ v) else v

def solve (k : ℕ) := loop A b offset k (fun _ => 0)

theorem write_eq (i : Fin n) (v : Vec n) :
    write A b offset i v = Function.update v i (term A b offset i v) := by
  funext j
  by_cases e : j = i
  · subst j; simp [write]
  · simp [write,e]

theorem loop_step {k : ℕ} (h : k < n) (v : Vec n) :
    loop A b offset (k+1) v = loop A b offset k (write A b offset ⟨k,h⟩ v) := by
  rw [loop,dite_eq_left h]

theorem fixed {k : ℕ} (v : Vec n) (j : Fin n) (hj : k ≤ j.val) :
    loop A b offset k v j = v j := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    have hk : k < n := lt_of_lt_of_le hj j.isLt.le
    rw [loop_step _ _ _ hk,ih _ (by omega),write,ite_eq_right]
    exact fun e => (show j.val ≠ k by omega) (congrArg Fin.val e)

#print axioms nearest
#print axioms term
#print axioms write
#print axioms loop
#print axioms solve
end CVPRelease.Backsolve
