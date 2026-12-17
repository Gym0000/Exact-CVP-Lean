import ExactCVP.ReleaseVerifyBlockCode

/-!
# Arithmetic and layout of the three reads

The quotient pipeline never forms the cube of the dimension. The proof
relates it to the specification even when the candidate exceeds that cube.
-/
namespace CVPRelease.VerifyBlock

open CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm LinftySVP.Layered.Main
open RSA.RAM.Lib RSA.RAM.Lib.Compose

variable {N base v : ℕ} {W : Window} {x : Block N} {m : Memory}

theorem decode_digits (hN : 0 < N) (v : ℕ) :
    decode hN v = (digit hN (v/N/N), digit hN (v/N), digit hN v) := by
  have div : v % N^3 / N = v / N % (N*N) := by
    rw [pow_succ, pow_two, Nat.mod_mul_left_div_self]
  unfold decode digit
  simp only [div, Nat.mod_mul_left_div_self, Nat.mod_mod,
    Nat.mod_mod_of_dvd (v/N) (Nat.dvd_mul_left N N),
    Nat.mod_mod_of_dvd v (show N ∣ N^3 by exact dvd_pow_self _ (by decide))]

/-- Equality by two ordinary, strictly positive denominator divisions. -/
theorem quotient_test (a b : ℕ) :
    (((a : ℤ)+1) / ((b : ℤ)+1)) * (((b : ℤ)+1) / ((a : ℤ)+1)) =
      if a = b then 1 else 0 := by
  rw [← Int.natCast_succ, ← Int.natCast_succ, ← Int.natCast_ediv, ← Int.natCast_ediv]
  rcases lt_trichotomy a b with h | rfl | h
  · rw [Nat.div_eq_of_lt (Nat.succ_lt_succ h), ite_eq_right h.ne]
    simp
  · rw [Nat.div_self (Nat.succ_pos _), ite_eq_left rfl]
    simp
  · rw [Nat.div_eq_of_lt (Nat.succ_lt_succ h), ite_eq_right h.ne']
    simp

theorem sum_eq (x : Block N) (p : Coord N) :
    (x.ab p.1 p.2.1 : ℤ) + x.bc p.2.1 p.2.2 + x.ca p.2.2 p.1 = (value x 0 p : ℤ) := by
  simp [value]

/-- The selected word addresses in the three resident squares. -/
def abAddr (base : ℕ) (p : Coord N) := base + p.1.val*N + p.2.1.val
def bcAddr (base : ℕ) (p : Coord N) := base + N*N + p.2.1.val*N + p.2.2.val
def caAddr (base : ℕ) (p : Coord N) := base + N*N + N*N + p.2.2.val*N + p.1.val

theorem in_tables (base : ℕ) (p : Coord N) :
    abAddr base p ∈ rg base (N*N) ∧ bcAddr base p ∈ rg (base+N*N) (N*N) ∧
    caAddr base p ∈ rg (base+N*N+N*N) (N*N) :=
  ⟨Edge.row_mem _ _ _, Edge.row_mem _ _ _, Edge.row_mem _ _ _⟩

theorem read_encoded (encoded : BlockABI.Encoded m base x) (p : Coord N) :
    m (abAddr base p) = (x.ab p.1 p.2.1 : ℤ) ∧
    m (bcAddr base p) = (x.bc p.2.1 p.2.2 : ℤ) ∧
    m (caAddr base p) = (x.ca p.2.2 p.1 : ℤ) :=
  ⟨encoded.1 _ _, encoded.2.1 _ _, encoded.2.2 _ _⟩

/-- Precisely the words overwritten before the loads. -/
def early : Finset ℕ := rg 20 6 ∪ rg 251 3

theorem mem_early {a : ℕ} :
    a ∈ early ↔ (20 ≤ a ∧ a < 26) ∨ (251 ≤ a ∧ a < 254) := by
  simp only [early, Finset.mem_union, mem_rg]

theorem early_subset : early ⊆ writes := by
  intro a ha
  rw [mem_early] at ha
  rw [mem_writes]
  omega

/-- Only the selected cells need to survive the address calculation.
Placing the block above the register bank suffices uniformly. -/
structure Separate (base : ℕ) (p : Coord N) : Prop where
  ab : abAddr base p ∉ early
  bc : bcAddr base p ∉ early
  ca : caAddr base p ∉ early

theorem separate_high (high : 256 < base) (p : Coord N) : Separate base p := by
  constructor <;> simp only [mem_early, abAddr, bcAddr, caAddr] <;> omega

/-- Accounting hypotheses for a candidate. The upper address is exclusive. -/
structure Room (W : Window) (base N : ℕ) : Prop where
  ctrl : 256 < W.hi
  tables : base + N*N + N*N + N*N ≤ W.hi

theorem Room.dim (r : Room W base N) : N ≤ W.hi :=
  (Nat.le_mul_self N).trans (by have := r.tables; omega)

theorem Room.bounds (r : Room W base N) (p : Coord N) :
    abAddr base p < W.hi ∧ bcAddr base p < W.hi ∧ caAddr base p < W.hi := by
  obtain ⟨a,b,c⟩ := in_tables base p
  simp only [mem_rg] at a b c
  have := r.tables
  omega

/-- Word widths are needed only for the supplied candidate and the actual triple. -/
structure Widths (W : Window) (x : Block N) (p : Coord N) (v : ℕ) : Prop where
  cand : v.size ≤ W.width
  ab : (x.ab p.1 p.2.1).size ≤ W.width
  bc : (x.bc p.2.1 p.2.2).size ≤ W.width
  ca : (x.ca p.2.2 p.1).size ≤ W.width

theorem Widths.of_fits (p : Coord N) (hv : v.size ≤ W.width) (hx : Fits x W.width) :
    Widths W x p v :=
  ⟨hv, Nat.size_le.mpr (hx _ _).1, Nat.size_le.mpr (hx _ _).2.1,
    Nat.size_le.mpr (hx _ _).2.2⟩

theorem Widths.total {p : Coord N} (h : Widths W x p v) :
    bits ((x.ab p.1 p.2.1 : ℤ) + x.bc p.2.1 p.2.2) ≤ W.width + 1 ∧
    bits (value x 0 p : ℤ) ≤ W.width + 2 := by
  have ab : bits (x.ab p.1 p.2.1 : ℤ) ≤ W.width := h.ab
  have bc : bits (x.bc p.2.1 p.2.2 : ℤ) ≤ W.width := h.bc
  have ca : bits (x.ca p.2.2 p.1 : ℤ) ≤ W.width := h.ca
  have partialSum := bits_add_bound _ _ ab bc
  rw [← sum_eq]
  exact ⟨partialSum, bits_add_bound _ _ partialSum (ca.trans (Nat.le_succ _))⟩

/-- The extra three bits cover both additions and the increment. -/
theorem width_room (r : Room W base N) : W.width + 3 ≤ (W.env 0).width := by
  have h : 1 ≤ addressBits W.hi :=
    Nat.size_le_size (show 1 ≤ W.hi by have := r.ctrl; omega)
  simp only [Window.env, Nat.max_zero]
  omega

#print axioms decode_digits
#print axioms quotient_test
#print axioms read_encoded
#print axioms Widths.total

end CVPRelease.VerifyBlock
