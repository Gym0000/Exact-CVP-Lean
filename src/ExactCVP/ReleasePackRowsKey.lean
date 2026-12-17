import ExactCVP.ReleaseDistinct
import ExactCVP.ReleaseSetupCounters
import ExactCVP.ReleaseEdge

/-!
# Signed rows as bounded natural keys

After the first n coordinates the accumulator is strictly below the nth
power of the radix. In particular, multiplying by the radix before adding
the next digit is safe even when the final coordinate is negative.
-/

namespace CVPRelease.PackRows

open LinftySVP.Algorithm
open Split (IntTable)

variable {u d w n : ℕ} {x y : Fin d → ℤ} {X : IntTable u d}

def scale (w : ℕ) : ℕ := Nat.pow 2 w

theorem scale_eq (w : ℕ) : scale w = 2 ^ w := rfl

def radix (w : ℕ) : ℕ := scale w + scale w
def keyBits (w d : ℕ) : ℕ := (w + 1) * d
def digit (w : ℕ) (z : ℤ) : ℕ := (z + scale w).toNat

theorem radix_eq (w : ℕ) : radix w = 2 ^ (w+1) := by
  rw [pow_succ, mul_two]
  rfl

theorem fits_iff {z : ℤ} : bits z ≤ w ↔ |z| < (2 : ℤ) ^ w := by
  change z.natAbs.size ≤ w ↔ _
  rw [Nat.size_le, ← Int.natCast_natAbs]
  norm_cast

theorem digit_spec {z : ℤ} (h : bits z ≤ w) :
    (digit w z : ℤ) = z + scale w ∧ digit w z < radix w := by
  have hz : z.natAbs < scale w := Nat.size_le.mp h
  unfold digit radix
  omega

/-- The total definition stops extending the prefix at the row boundary. -/
def accum (w : ℕ) (x : Fin d → ℤ) : ℕ → ℕ
  | 0 => 0
  | n+1 => if h : n < d then accum w x n * radix w + digit w (x ⟨n,h⟩)
           else accum w x n

def key (w : ℕ) (x : Fin d → ℤ) : ℕ := accum w x d
def keys (w : ℕ) (X : IntTable u d) : Fin u → ℕ := fun i => key w (X i)

theorem accum_step (w : ℕ) (x : Fin d → ℤ) (i : Fin d) :
    accum w x (i.val+1) = accum w x i.val * radix w + digit w (x i) := by
  simp [accum, i.isLt]

private theorem extend_lt {a b r p : ℕ} (h : a < b) (hp : p < r) :
    a * r + p < b * r := by
  have le := Nat.mul_le_mul_right r h
  rw [Nat.succ_mul] at le
  omega

theorem accum_lt (hx : Edge.Fits w x) (hn : n ≤ d) :
    accum w x n < 2 ^ keyBits w n := by
  induction n with
  | zero => simp [accum, keyBits]
  | succ n ih =>
    let i : Fin d := ⟨n, hn⟩
    change accum w x (i.val + 1) < _
    rw [accum_step, keyBits, Nat.mul_succ, pow_add, ← radix_eq]
    exact extend_lt (ih (by omega)) (digit_spec (hx i)).2

theorem key_lt (hx : Edge.Fits w x) : key w x < 2 ^ ((w+1)*d) :=
  accum_lt hx le_rfl

theorem keys_lt (hx : Edge.FitsTable w X) (i : Fin u) :
    keys w X i < 2 ^ keyBits w d := key_lt (hx i)

theorem accum_width (hx : Edge.Fits w x) (hn : n ≤ d) :
    (accum w x n).size ≤ keyBits w d :=
  (Nat.size_le.mpr (accum_lt hx hn)).trans (Nat.mul_le_mul_left _ hn)

theorem product_width (hx : Edge.Fits w x) (i : Fin d) :
    (accum w x i.val * radix w).size ≤ keyBits w d := by
  apply (Nat.size_le_size _).trans (accum_width hx (show i.val + 1 ≤ d from i.isLt))
  rw [accum_step]
  exact Nat.le_add_right ..

private theorem split_digit {a b r p q : ℕ} (hp : p < r) (hq : q < r)
    (eq : a * r + p = b * r + q) : a = b ∧ p = q := by
  rcases lt_trichotomy a b with h | h | h
  · have := extend_lt h hp
    omega
  · subst b
    exact ⟨rfl, Nat.add_left_cancel eq⟩
  · have := extend_lt h hq
    omega

theorem accum_injective (hx : Edge.Fits w x) (hy : Edge.Fits w y) (hn : n ≤ d)
    (eq : accum w x n = accum w y n) : ∀ i : Fin d, i.val < n → x i = y i := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    let j : Fin d := ⟨n, hn⟩
    change accum w x (j.val + 1) = accum w y (j.val + 1) at eq
    rw [accum_step, accum_step] at eq
    obtain ⟨tx, bx⟩ := digit_spec (hx j)
    obtain ⟨ty, by'⟩ := digit_spec (hy j)
    obtain ⟨same, last⟩ := split_digit bx by' eq
    intro i hi
    by_cases e : i.val = n
    · have he : i = j := Fin.ext e
      rw [he]
      omega
    · exact ih (by omega) same i (by omega)

/-- The encoding identifies exactly equal signed vectors, including empty ones. -/
theorem key_eq_iff (hx : Edge.Fits w x) (hy : Edge.Fits w y) :
    key w x = key w y ↔ x = y :=
  ⟨fun eq => funext fun i => accum_injective hx hy le_rfl eq i i.isLt, congrArg (key w)⟩

theorem keys_eq_iff (hx : Edge.FitsTable w X) (i j : Fin u) :
    keys w X i = keys w X j ↔ X i = X j := key_eq_iff (hx i) (hx j)

#print axioms key
#print axioms keys_lt
#print axioms key_eq_iff

end CVPRelease.PackRows
