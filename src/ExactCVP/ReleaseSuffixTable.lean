import ExactCVP.ReleaseSuffixArithmetic

/-!
# A materialized integer table and its bounded draw

The builder closes over one computed minimum and collects one integer per row.
Only an array of naturals reaches the sampler. Total and ticket search both
read this array, so repeated draws never evaluate a rational coin.
-/

namespace CVPRelease.Suffix

open Finset
open scoped Real

variable {N r a : ℕ} {P : Type*}

/-- Evaluate a finite function in order, storing all its values. -/
def collect : {n : ℕ} → (Fin n → ℕ) → List ℕ
  | 0, _ => []
  | _ + 1, A => A Weights.Pure.first :: collect (fun i => A i.succ)

theorem length_collect : ∀ {n : ℕ} (A : Fin n → ℕ), (collect A).length = n
  | 0, _ => rfl
  | _ + 1, A => congrArg Nat.succ (length_collect (fun i => A i.succ))

theorem collect_eq (A : Fin N → ℕ) : collect A = List.ofFn A := by
  induction N with
  | zero => rfl
  | succ n ih => rw [collect, List.ofFn_succ, ih, Weights.Pure.first_eq]

/-- A fully evaluated array with its length in the type. -/
abbrev Table (N : ℕ) := Vector ℕ N

def store (A : Fin N → ℕ) : Table N := ⟨⟨collect A⟩, length_collect A⟩

/-- An in-bounds array read. -/
def lookup (t : Table N) (i : Fin N) : ℕ :=
  t.toArray[i.val]'(Nat.lt_of_lt_of_eq i.isLt t.size_toArray.symm)

theorem lookup_store (A : Fin N → ℕ) (i : Fin N) : lookup (store A) i = A i := by
  change (collect A)[i.val]'(Nat.lt_of_lt_of_eq i.isLt (length_collect A).symm) = _
  simp [collect_eq]

/-- Compute the minimum once before filling the array. -/
def build (v : Fin N → ℚ) (hN : 0 < N) (q : ℚ) (b : ℕ) : Table N :=
  let m := minimum v hN
  store fun i => numerator b (v i) m q

/-- The integer range of the bounded ticket generator. -/
def total (t : Table N) : ℕ := Weights.Pure.total (lookup t)

/-- Number of independent bit coordinates in the complete random input. -/
def tapeBits (t : Table N) (r : ℕ) : ℕ := r * Nat.clog 2 (total t)

abbrev Tape (t : Table N) (r : ℕ) := Weights.FlatTape (total t) r

/-- The option records exhaustion separately from any valid ticket. -/
def attempt (t : Table N) (bits : Tape t r) : Option (Fin (total t)) :=
  Weights.Pure.firstAccepted (total t) (Weights.blocks bits)

/-- Draw an index, with an arbitrary fallback on exhaustion. -/
def drawIndex (t : Table N) (fallback : Fin N) (bits : Tape t r) : Fin N :=
  Weights.Pure.drawBits (lookup t) fallback bits

/-- The executable payload sampler. It takes an already prepared table. -/
def draw (t : Table N) (fallback : Fin N) (f : Fin N → P) (bits : Tape t r) : P :=
  f (drawIndex t fallback bits)

theorem draw_eq (t : Table N) (fallback : Fin N) (f : Fin N → P) (bits : Tape t r) :
    draw t fallback f bits =
      f (match attempt t bits with
        | some ticket => Weights.Pure.ticket (lookup t) ticket
        | none => fallback) := by
  unfold draw drawIndex Weights.Pure.drawBits Weights.Pure.draw attempt total
  cases Weights.Pure.firstAccepted (Weights.Pure.total (lookup t)) (Weights.blocks bits) <;> rfl

theorem draw_of_none (t : Table N) (fallback : Fin N) (f : Fin N → P) (bits : Tape t r)
    (h : attempt t bits = none) : draw t fallback f bits = f fallback := by
  rw [draw_eq, h]

theorem draw_zero (t : Table N) (fallback : Fin N) (f : Fin N → P) (bits : Tape t 0) :
    draw t fallback f bits = f fallback :=
  draw_of_none _ _ _ _ rfl

theorem total_eq_sum (t : Table N) : total t = ∑ i, lookup t i := by
  rw [total, Weights.Pure.total_eq, Weights.total_eq_sum]

theorem tape_card (t : Table N) (r : ℕ) :
    Fintype.card (Tape t r) = 2 ^ tapeBits t r := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rfl

section Build

variable (v : Fin N → ℚ) (hN : 0 < N) (q : ℚ) (b : ℕ)

theorem lookup_build (i : Fin N) :
    lookup (build v hN q b) i = numerator b (v i) (minimum v hN) q :=
  lookup_store _ i

theorem lookup_rounded (i : Fin N) :
    lookup (build v hN q b) i =
      G2.CVPBridge.roundedCoin b ((v i - minimum v hN) / q) := by
  rw [lookup_build, numerator_eq]

theorem lookup_cutoff (hb : 0 < b) (i : Fin N) :
    lookup (build v hN q b) i =
      (Coin.cutoffRun b ((v i - minimum v hN) / q)).out := by
  rw [lookup_build, numerator_cutoff hb]

theorem lookup_min (i : Fin N) (hi : minimum v hN = v i) :
    lookup (build v hN q b) i = 2 ^ b := by
  rw [lookup_build, hi, numerator_at_min]

theorem lookup_le (i : Fin N) : lookup (build v hN q b) i ≤ 2 ^ b := by
  rw [lookup_build]
  exact numerator_le _ _ _ _

theorem lookup_size (i : Fin N) : (lookup (build v hN q b) i).size ≤ b + 1 :=
  (Nat.size_le_size (lookup_le v hN q b i)).trans_eq Nat.size_pow

/-- One minimizer realizes the full numerator, even with ties and at b = 0. -/
theorem total_bounds :
    2 ^ b ≤ total (build v hN q b) ∧ total (build v hN q b) ≤ N * 2 ^ b := by
  rw [total_eq_sum]
  obtain ⟨i, hi⟩ := (minimum_spec v hN).2
  refine ⟨(lookup_min v hN q b i hi).ge.trans
    (single_le_sum (f := lookup (build v hN q b)) (fun _ _ => Nat.zero_le _) (mem_univ i)), ?_⟩
  calc
    _ ≤ ∑ _i : Fin N, 2 ^ b := sum_le_sum fun j _ => lookup_le v hN q b j
    _ = _ := by simp

theorem total_pos : 0 < total (build v hN q b) :=
  (Nat.two_pow_pos b).trans_le (total_bounds v hN q b).1

theorem total_le_pow (ha : N ≤ 2 ^ a) : total (build v hN q b) ≤ 2 ^ (a + b) := by
  rw [pow_add]
  exact (total_bounds v hN q b).2.trans (Nat.mul_le_mul_right _ ha)

/-- Storing the endpoint itself can require one more bit than a ticket. -/
theorem total_size (ha : N ≤ 2 ^ a) :
    b + 1 ≤ (total (build v hN q b)).size ∧
      (total (build v hN q b)).size ≤ a + b + 1 := by
  have lo := Nat.size_le_size (total_bounds v hN q b).1
  have hi := Nat.size_le_size (total_le_pow v hN q b ha)
  rw [Nat.size_pow] at lo hi
  exact ⟨lo, hi⟩

theorem ticket_width (ha : N ≤ 2 ^ a) :
    b ≤ Nat.clog 2 (total (build v hN q b)) ∧
      Nat.clog 2 (total (build v hN q b)) ≤ a + b := by
  have lo := Nat.clog_mono_right 2 (total_bounds v hN q b).1
  rw [Nat.clog_pow _ _ (by decide)] at lo
  exact ⟨lo, (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (total_le_pow v hN q b ha)⟩

theorem tapeBits_bounds (ha : N ≤ 2 ^ a) (r : ℕ) :
    r * b ≤ tapeBits (build v hN q b) r ∧ tapeBits (build v hN q b) r ≤ r * (a + b) :=
  ⟨Nat.mul_le_mul_left _ (ticket_width v hN q b ha).1,
    Nat.mul_le_mul_left _ (ticket_width v hN q b ha).2⟩

/-- Relative to the shifted real Gaussian, each stored numerator has
absolute error at most one unit in the last place after scaling. -/
theorem lookup_error (hq : 0 < q) (i : Fin N) :
    |(lookup (build v hN q b) i : ℝ) / 2 ^ b -
      Weights.shiftedGaussian hN (π / (q : ℝ)) (fun j => (v j : ℝ)) i| ≤ 1 / 2 ^ b := by
  rw [lookup_build, Weights.shiftedGaussian, ← minimum_cast]
  have he := numerator_error b ((minimum_spec v hN).1 i) hq
  rw [Rat.cast_div, Rat.cast_sub] at he
  convert he using 3
  congr 1
  ring

end Build

end CVPRelease.Suffix
