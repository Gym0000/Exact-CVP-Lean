import ExactCVP.ReleaseHashBlockCode

/-! # Arithmetic and interval bounds for a single padded square -/

namespace CVPRelease.HashBlock

open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVPRelease.Edge (ExactRun)

variable {N P B D r l target base dst : ℕ} {rhs : ℤ} {x : Block N} {W : Window}

theorem Layout.room (h : Layout W N P base dst) : 256 < W.hi :=
  h.dstLow.trans_le ((Nat.le_add_right ..).trans h.dstEnd)

theorem Layout.square (h : Layout W N P base dst) : P*P ≤ W.hi := by
  have := h.dstEnd
  unfold OutStream.zwtCount at this
  omega

theorem Layout.inputSquare (h : Layout W N P base dst) : N*N ≤ W.hi := by
  have := h.srcEnd
  omega

theorem Layout.side (h : Layout W N P base dst) : P ≤ W.hi :=
  (Nat.le_mul_self P).trans h.square

theorem Layout.cutoff (h : Layout W N P base dst) (fit : N ≤ P) : P + N ≤ W.hi := by
  have := h.dstEnd
  unfold OutStream.zwtCount at this
  have := Nat.le_mul_self P
  omega

/-- The arithmetic gate is valid for all padded coordinates, including
the last coordinate and the singleton input square. -/
theorem gate_value (hN : 0 < N) (fit : N ≤ P) (i : Fin P) :
    (i.val : ℤ) * (((P : ℤ) + N - 1 - i.val) / P) = ((duplicate hN i).val : ℤ) := by
  have hp : 0 < (P : ℤ) := by omega
  unfold duplicate
  split
  · have lo : 1 ≤ ((P : ℤ) + N - 1 - i.val) / P :=
      (Int.le_ediv_iff_mul_le hp).mpr (by omega)
    have hi : ((P : ℤ) + N - 1 - i.val) / P < 2 :=
      Int.ediv_lt_of_lt_mul hp (by omega)
    rw [show ((P : ℤ) + N - 1 - i.val) / P = 1 by omega, mul_one]
  · have lo : 0 ≤ ((P : ℤ) + N - 1 - i.val) / P :=
      Int.ediv_nonneg (by omega) hp.le
    have hi : ((P : ℤ) + N - 1 - i.val) / P < 1 :=
      Int.ediv_lt_of_lt_mul hp (by omega)
    rw [show ((P : ℤ) + N - 1 - i.val) / P = 0 by omega, mul_zero]
    rfl

theorem div_bits (a b : ℤ) : bits (a / b) ≤ bits a :=
  Nat.size_le_size (Int.natAbs_ediv_le_natAbs a b)

theorem mod_bits (a : ℤ) {b : ℤ} (hb : 0 < b) : bits (a % b) ≤ bits b := by
  have := Int.emod_nonneg a hb.ne'
  have := Int.emod_lt_of_pos a hb
  exact Nat.size_le_size (by omega : (a % b).natAbs ≤ b.natAbs)

theorem power_value (p : ℕ) :
    let q := (p : ℤ) * p
    let t := q*q
    t*t*q = blocks p := by
  dsimp [blocks]
  ring

theorem blocks_bits (hp : P.size ≤ B) : bits (blocks P) ≤ 10*B := by
  have b : bits (P : ℤ) ≤ B := hp
  have sq := bits_mul_bound (P : ℤ) P
  have four := bits_mul_bound ((P : ℤ)*P) ((P : ℤ)*P)
  have eight := bits_mul_bound ((P : ℤ)*P*((P : ℤ)*P)) ((P : ℤ)*P*((P : ℤ)*P))
  rw [← power_value]
  exact (bits_mul_bound ..).trans (by omega)

theorem modulus_bits (hp : P.size ≤ B) (hd : D.size ≤ B) :
    bits (blocks P * (D : ℤ)) ≤ 11*B := by
  have d : bits (D : ℤ) ≤ B := hd
  have p := blocks_bits hp
  exact (bits_mul_bound ..).trans (by omega)

/-- All common operand bounds needed by the three invocations per iteration. -/
structure HashBounds (W : Window) (P D r l B : ℕ) : Prop where
  pos : 0 < blocks P * (D : ℤ)
  modulus : bits (blocks P * (D : ℤ)) ≤ 11*B
  denom : bits (D : ℤ) ≤ B
  multiplier : bits (r : ℤ) ≤ B
  shift : bits ((2 : ℤ)^l) ≤ B
  space : 11*B+1 ≤ (W.env 0).width

theorem Widths.hash (h : Widths x P D r l target rhs B)
    (hp : 2 ≤ P) (hd : 0 < D) (hw : width B ≤ W.width) : HashBounds W P D r l B := by
  have pos := blocks_ge hp
  refine ⟨Int.mul_pos (by omega) (by omega), modulus_bits h.side h.denom,
    h.denom, h.multiplier, ?_, ?_⟩
  · have ht : bits (((2^l : ℕ) : ℤ)) ≤ B := h.shift
    simpa using ht
  · unfold width at hw
    simp only [Window.env]
    omega

/-- Mathematical result of the six arithmetic instructions in a cell.
The input comes from a nonnegative encoded block. The intermediate
difference and its product with r may be negative. -/
def valueAt (P D r l a : ℕ) (g s : ℤ) : ℤ :=
  high (blocks P) D r (((a >>> l : ℕ) : ℤ) - g) - s

theorem shift_value (a l : ℕ) : (a : ℤ) / 2^l = ((a >>> l : ℕ) : ℤ) := by
  rw [Nat.shiftRight_eq_div_pow, Int.natCast_ediv]
  simp

theorem value_bits {g s : ℤ} (h : HashBounds W P D r l B)
    (a : ℕ) (hs : bits s ≤ B) : bits (valueAt P D r l a g s) ≤ width B := by
  unfold valueAt high width
  apply bits_sub_bound
  · exact (div_bits ..).trans ((mod_bits _ h.pos).trans h.modulus)
  · omega

theorem Layout.protect (lay : Layout W N P base dst) {a : ℕ}
    (lo : base ≤ a) (hi : a < base + 3*(N*N)) : a ∉ writes dst P := by
  have h := lay.srcLow
  intro ha
  rcases Finset.mem_union.mp ha with reg | out
  · rw [mem_scratch] at reg
    omega
  · exact Finset.disjoint_left.mp lay.sep (mem_rg.mpr ⟨lo,hi⟩) out

theorem Layout.descriptor (lay : Layout W N P base dst) {i : ℕ}
    (lo : 210 ≤ i) (hi : i ≤ 255) : i ∉ writes dst P := by
  have := lay.dstLow
  rw [mem_writes, mem_scratch]
  omega

end CVPRelease.HashBlock

#print axioms CVPRelease.HashBlock.gate_value
#print axioms CVPRelease.HashBlock.Widths.hash
#print axioms CVPRelease.HashBlock.value_bits
