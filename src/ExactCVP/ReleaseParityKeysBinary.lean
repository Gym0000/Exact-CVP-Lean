import ExactCVP.ReleaseWinnerRAM
import ExactCVP.ReleaseWinnerClient
import ExactCVP.ReleaseScoreRAM

/-!
# Signed parity keys

Coordinate zero is the least significant bit. Processing a row from its
last coordinate down to zero lets the machine use only doubling and the
Euclidean remainder modulo two, including on negative coefficients.
-/

namespace CVPRelease.ParityKeys

variable {n m : ℕ}

/-- Binary encoding of a list of signed coefficients, low bit first. -/
def encode : List ℤ → ℤ
  | [] => 0
  | z :: zs => let a := encode zs; a + a + z % 2

theorem encode_range (zs : List ℤ) :
    0 ≤ encode zs ∧ encode zs < ((2 ^ zs.length : ℕ) : ℤ) := by
  induction zs with
  | nil => simp [encode]
  | cons z zs ih =>
    rw [List.length_cons, pow_succ, Int.natCast_mul, encode]
    omega

theorem encode_eq_iff {xs ys : List ℤ} (len : xs.length = ys.length) :
    encode xs = encode ys ↔ xs.map (· % 2) = ys.map (· % 2) := by
  induction xs generalizing ys with
  | nil =>
    cases ys <;> simp_all [encode]
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      have eq := ih (Nat.succ.inj len)
      rw [List.map_cons, List.map_cons, List.cons.injEq, ← eq, encode, encode]
      omega

/-- Value in the accumulator just before coordinate j-1 is processed. -/
def suffix (x : Spec.Coeff n) (j : ℕ) := encode ((List.ofFn x).drop j)

theorem suffix_start (x : Spec.Coeff n) : suffix x n = 0 := by
  rw [suffix, List.drop_eq_nil_of_le (by simp), encode]

theorem suffix_step (x : Spec.Coeff n) (j : Fin n) :
    suffix x j.val = suffix x (j.val+1) + suffix x (j.val+1) + x j % 2 := by
  have hj : j.val < (List.ofFn x).length := by simp
  unfold suffix
  rw [List.drop_eq_getElem_cons hj, encode, List.getElem_ofFn]

theorem suffix_range (x : Spec.Coeff n) (j : ℕ) :
    0 ≤ suffix x j ∧ suffix x j < ((2 ^ (n-j) : ℕ) : ℤ) := by
  simpa only [suffix, List.length_drop, List.length_ofFn] using
    encode_range ((List.ofFn x).drop j)

/-- The physical integer returned when all coordinates have been consumed. -/
def key (x : Spec.Coeff n) : ℤ := suffix x 0

theorem key_range (x : Spec.Coeff n) :
    0 ≤ key x ∧ key x < (2 : ℤ) ^ n := by
  simpa [key] using suffix_range x 0

theorem key_eq_iff (x y : Spec.Coeff n) :
    key x = key y ↔ CVP.NearTable.parity x = CVP.NearTable.parity y := by
  simp only [key, suffix, List.drop_zero]
  rw [encode_eq_iff (by simp), List.map_ofFn, List.map_ofFn]
  exact List.ofFn_injective.eq_iff

/-- Natural offsets for the direct dictionaries. The cast back to a machine
word recovers the accumulator exactly. -/
def keys (xs : List (Spec.Coeff n)) (i : Fin xs.length) : ℕ := (key (xs.get i)).toNat

theorem keys_cast (xs : List (Spec.Coeff n)) (i : Fin xs.length) :
    (keys xs i : ℤ) = key (xs.get i) := Int.toNat_of_nonneg (key_range _).1

theorem keys_lt (xs : List (Spec.Coeff n)) (i : Fin xs.length) : keys xs i < 2 ^ n := by
  have h : (keys xs i : ℤ) < (2 : ℤ) ^ n := (keys_cast xs i) ▸ (key_range (xs.get i)).2
  exact_mod_cast h

theorem keys_same (xs : List (Spec.Coeff n)) (i j : Fin xs.length) :
    keys xs i = keys xs j ↔
      CVP.NearTable.parity (xs.get i) = CVP.NearTable.parity (xs.get j) := by
  rw [← key_eq_iff, ← keys_cast xs i, ← keys_cast xs j, Int.natCast_inj]

variable (A : Spec.Basis m n) (t : Fin m → ℚ) (xs : List (Spec.Coeff n))

theorem pairs_eq :
    (Winners.pairs (keys xs) (WinnerClient.score A t xs)).map (fun p => (p.1.val, p.2.val)) =
      CleanList.selectIds A t xs :=
  WinnerClient.pairs_eq A t xs _ (keys_same xs)

theorem ids_eq :
    (Winners.ids (keys xs) (WinnerClient.score A t xs)).map (fun i => (i.val : ℤ)) =
      (CleanList.selectIds A t xs).map (fun p => (p.2 : ℤ)) := by
  rw [← pairs_eq, Winners.ids, List.map_map, List.map_map]
  rfl

theorem gather_eq :
    (Winners.ids (keys xs) (WinnerClient.score A t xs)).map xs.get =
      CVP.NearTable.representatives A t xs :=
  WinnerClient.gather_eq A t xs _ (keys_same xs)

#print axioms encode_range
#print axioms encode_eq_iff
#print axioms suffix
#print axioms suffix_start
#print axioms suffix_step
#print axioms suffix_range
#print axioms keys_cast
#print axioms keys_same
#print axioms encode
#print axioms key
#print axioms keys
#print axioms key_range
#print axioms key_eq_iff
#print axioms keys_lt
#print axioms pairs_eq
#print axioms ids_eq
#print axioms gather_eq

end CVPRelease.ParityKeys
