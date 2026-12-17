import ExactCVP.ReleaseShiftBlockNormalize

/-! # Binary lengths and width budget for setup -/

namespace CVPRelease.ShiftBlock

open CVP.Checks.AVW CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

variable {N w x h : ℕ}

/-- Eight bits above the encoded entries cover differences, powers,
and both small-integer counter formulas. Addresses are priced separately. -/
def width (w N : ℕ) : ℕ := edgeWidth w N + 8

def padArg (N h : ℕ) : ℕ := max 2 (max N h) - 1

theorem size_log {n : ℕ} (pos : 0 < n) : n.size = n.log2 + 1 := by
  have hi : n.size ≤ n.log2 + 1 := Nat.size_le.mpr Nat.lt_log2_self
  have lo : ¬ n.size ≤ n.log2 := fun le =>
    (Nat.log2_self_le pos.ne').not_gt (Nat.size_le.mp le)
  omega

theorem height_eq (x : ℕ) : max 1 x.size = x.log2 + 1 := by
  by_cases e : x = 0
  · subst x
    decide
  · rw [max_eq_right (Nat.size_pos.mpr (Nat.pos_of_ne_zero e)), size_log (Nat.pos_of_ne_zero e)]

theorem height_le (small : x.size ≤ edgeWidth w N) : x.log2 + 1 ≤ edgeWidth w N := by
  rw [← height_eq]
  exact max_le (by unfold edgeWidth; omega) small

theorem arg_pos (N h : ℕ) : 0 < padArg N h := by unfold padArg; omega

theorem padArg_size (small : h ≤ edgeWidth w N) : (padArg N h).size ≤ edgeWidth w N := by
  have two : (2 : ℕ).size ≤ edgeWidth w N := by
    change 2 ≤ _
    unfold edgeWidth
    omega
  have wn : N.size ≤ edgeWidth w N := by have := dim_size N; unfold edgeWidth; omega
  have wh := (Setup.size_self h).trans small
  exact (Nat.size_le_size (Nat.sub_le _ 1)).trans (max_size two (max_size wn wh))

theorem pad_eq (N h : ℕ) : padSize N h = 2^(padArg N h).size := by
  rw [size_log (arg_pos N h)]
  rfl

theorem mult_eq (N h : ℕ) :
    Walk.multiplierBits N h = (padArg N h).size * 10 + (h + 3) := by
  rw [size_log (arg_pos N h)]
  rfl

theorem reps_eq (pos : 0 < h) :
    Vote.repetitions (Signed.precision h) = 16 * (h.size + 12) := by
  rw [Vote.repetitions, Signed.precision, size_log pos]

/-- The only arithmetic values in the two counter formulas that are
not themselves loop indices or literals. -/
theorem counter_bits (small : h ≤ edgeWidth w N) :
    bits ((h : ℤ) + 3) ≤ edgeWidth w N + 3 ∧
    bits (((padArg N h).size : ℤ) * 10) ≤ edgeWidth w N + 4 ∧
    bits ((h.size : ℤ) + 12) ≤ edgeWidth w N + 3 ∧
    bits (Walk.multiplierBits N h : ℤ) ≤ width w N ∧
    bits (16 * ((h.size : ℤ) + 12)) ≤ width w N := by
  have wh : bits (h : ℤ) ≤ edgeWidth w N := (Setup.size_self _).trans small
  have wj : bits ((padArg N h).size : ℤ) ≤ edgeWidth w N :=
    (Setup.size_self _).trans (padArg_size small)
  have whs : bits (h.size : ℤ) ≤ edgeWidth w N := (Setup.size_self _).trans wh
  have lb : 2 ≤ edgeWidth w N := by unfold edgeWidth; omega
  have exp : bits ((h : ℤ) + 3) ≤ edgeWidth w N + 3 := by
    rw [← show ((h+3 : ℕ) : ℤ) = (h : ℤ) + 3 by simp]
    exact (Setup.size_self _).trans (by omega)
  have prod : bits (((padArg N h).size : ℤ) * 10) ≤ edgeWidth w N + 4 :=
    (bits_mul_bound ..).trans (Nat.add_le_add wj (by decide))
  have plus : bits ((h.size : ℤ) + 12) ≤ edgeWidth w N + 3 :=
    bits_add_bound _ _ (whs.trans (Nat.le_add_right _ 2))
      ((show bits (12 : ℤ) ≤ 4 by decide).trans (by omega))
  refine ⟨exp,prod,plus,?_,?_⟩
  · rw [mult_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_add]
    exact (bits_add_bound _ _ prod (exp.trans (by omega))).trans (by unfold width; omega)
  · exact (bits_mul_bound ..).trans
      ((Nat.add_le_add (show bits (16 : ℤ) ≤ 5 by decide) plus).trans (by unfold width; omega))

structure Budget (W : Window) (w N : ℕ) : Prop where
  room : 256 < W.hi
  fit : width w N ≤ (W.env 0).width

variable {W : Window}

theorem Budget.basic (b : Budget W w N) : 10 ≤ (W.env 0).width := by
  have := b.fit
  unfold width edgeWidth at this
  omega

theorem Budget.spare (b : Budget W w N) : edgeWidth w N + 8 ≤ (W.env 0).width := b.fit

theorem Budget.large (b : Budget W w N) : 2 ≤ (W.env 0).width :=
  le_trans (by decide) b.basic

theorem Budget.word (b : Budget W w N) {n : ℕ} (small : n ≤ edgeWidth w N) :
    addressBits n ≤ (W.env 0).width :=
  (Setup.size_self n).trans (small.trans (by have := b.spare; omega))

#print axioms height_eq
#print axioms counter_bits

end CVPRelease.ShiftBlock
