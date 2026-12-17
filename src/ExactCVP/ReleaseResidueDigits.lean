import ExactCVP.ReleaseMixture
import ExactCVP.ReleaseWeights

/-! # Whole-word residue sampling

A word below `p ^ n` represents a vector in base `p`, with the least
significant digit at coordinate zero. All comparisons with the cutoff take
place before decoding. The pure maps use unbounded natural arithmetic.
-/

namespace CVPRelease.Residue

open GDD.External

/-- Compute the remainder directly in the finite representation of a positive
modulus. At zero use the integer representation of `ZMod 0`. -/
def digit : (p : ℕ) → ℕ → ZMod p
  | 0, x => Int.ofNat x
  | p + 1, x => (⟨x % (p + 1), Nat.mod_lt x (Nat.succ_pos p)⟩ : Fin (p + 1))

/-- Read the whole accepted word as a vector of little-endian digits. -/
def digits (n p : ℕ) (x : Fin (Nat.pow p n)) : GFH.Residues n p :=
  fun i => digit p (x.val / Nat.pow p i.val)

/-- Horner evaluation of a digit vector, starting with its low digit. -/
def encode {p : ℕ} : {n : ℕ} → GFH.Residues n p → ℕ
  | 0, _ => 0
  | _ + 1, z => (z Weights.Pure.first).val + p * encode (fun i => z i.succ)

/-- Exact length of the independent fair-bit string. -/
def bitCount (n p r : ℕ) : ℕ := r * Nat.clog 2 (Nat.pow p n)

/-- One search through `r` consecutive words, retaining exhaustion explicitly. -/
def accepted (n p r : ℕ) (bits : Fin (bitCount n p r) → Bool) :
    Option (GFH.Residues n p) :=
  (Weights.Pure.firstAccepted (Nat.pow p n) (r := r) (Weights.blocks bits)).map (digits n p)

/-- On exhaustion supply the zero vector to the same downstream kernel. -/
def draw (n p r : ℕ) (bits : Fin (bitCount n p r) → Bool) : GFH.Residues n p :=
  (accepted n p r bits).getD (fun _ => digit p 0)

variable {n p r H : ℕ}

theorem digit_val (p x : ℕ) : (digit p x).val = x % p := by
  cases p with
  | zero => rw [Nat.mod_zero]; rfl
  | succ => rfl

theorem digit_zero (p : ℕ) : digit p 0 = 0 := by
  cases p <;> rfl

theorem digits_val (x : Fin (p ^ n)) (i : Fin n) :
    (digits n p x i).val = x.val / p ^ i.val % p :=
  digit_val _ _

theorem draw_eq (bits : Fin (bitCount n p r) → Bool) :
    draw n p r bits = (accepted n p r bits).getD 0 := by
  simp only [draw, digit_zero]
  rfl

/-- Dividing by the base shifts the vector one digit to the right. -/
theorem digits_tail [NeZero p] (x : Fin (p ^ (n + 1))) :
    (fun i : Fin n => digits (n + 1) p x i.succ) =
      digits n p ⟨x.val / p, (Nat.div_lt_iff_lt_mul (NeZero.pos p)).mpr
        (Nat.lt_of_lt_of_eq x.isLt (pow_succ p n))⟩ := by
  funext i
  change digit p (x.val / p ^ (i.val + 1)) = digit p (x.val / p / p ^ i.val)
  rw [Nat.div_div_eq_div_mul, pow_succ' p i.val]

/-- Reconstruct every in-range integer, including the unique zero-width word. -/
theorem encode_digits [NeZero p] (x : Fin (p ^ n)) : encode (digits n p x) = x.val := by
  induction n with
  | zero =>
    have hx : x.val < 1 := x.isLt
    exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hx)).symm
  | succ n ih =>
    rw [encode, digits_tail, ih, digits_val]
    change x.val / p ^ 0 % p + p * (x.val / p) = x.val
    rw [pow_zero, Nat.div_one, Nat.mod_add_div]

/-- The cardinality calculation only uses positivity of the modulus. -/
theorem card_residues (n p : ℕ) [NeZero p] :
    Fintype.card (GFH.Residues n p) = p ^ n := by
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]

/-- Division and remainder give a bijection for every positive base. -/
theorem digits_bijective (n p : ℕ) [NeZero p] : Function.Bijective (digits n p) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, (Fintype.card_fin _).trans (card_residues n p).symm⟩
  intro x y h
  exact Fin.ext ((encode_digits x).symm.trans ((congrArg encode h).trans (encode_digits y)))

theorem encode_lt [NeZero p] (z : GFH.Residues n p) : encode z < p ^ n := by
  obtain ⟨x, rfl⟩ := (digits_bijective n p).surjective z
  rw [encode_digits]
  exact x.isLt

theorem digits_encode [NeZero p] (z : GFH.Residues n p) :
    digits n p ⟨encode z, encode_lt z⟩ = z := by
  obtain ⟨x, rfl⟩ := (digits_bijective n p).surjective z
  exact congrArg (digits n p) (Fin.ext (encode_digits x))

/-- A shared upper bound on the number of residue bits across all sampled moduli. -/
theorem bitCount_le (n r : ℕ) (hp : p < 2 ^ (H + 17)) :
    bitCount n p r ≤ r * (n * (H + 17)) := by
  apply Nat.mul_le_mul_left
  apply Nat.clog_le_of_le_pow
  rw [Nat.mul_comm n, pow_mul]
  exact Nat.pow_le_pow_left hp.le n

/-- The actual modulus at any valid first bin satisfies the shared bound. -/
theorem candidate_bitCount_le (n r : ℕ) {u : ℕ} (hu : u ≤ H)
    (t : Fin (2 ^ (u + 16))) :
    bitCount n (Range.candidate (u + 16) t) r ≤ r * (n * (H + 17)) := by
  apply bitCount_le
  refine (Finset.mem_Ico.mp (Range.candidate_mem _ t)).2.trans_le ?_
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hu 17)

end CVPRelease.Residue
