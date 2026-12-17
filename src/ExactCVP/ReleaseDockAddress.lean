import ExactCVP.ReleaseCycleRun
import ExactCVP.ReleaseShiftBlock

/-!
# Placement of the signed walk buffers

The encoded block ends at `dst`. The next square triple includes its dimension
field. After that, the multiplier tape and the serialized queries use the same
starting address `p`, at different times. No wire length is needed at entry.
-/

namespace CVPRelease.Dock

open CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm LinftySVP.Layered.Main
open RSA.RAM.Lib RSA.RAM.Lib.Compose

/-- First cell after the three encoded squares. -/
def dst (base N : ℕ) := base + 3*(N*N)

/-- Common base of the initial tape and the later wire headers. -/
def p (base N h : ℕ) := dst base N + OutStream.zwtCount (padSize N h)

/-- Space for the payload using the available multiplier length as a digit bound. -/
def reserve (P m : ℕ) := (22*m + 2) * OutStream.zwtCount P

/-- Start of the guest bank. All addresses are calculated from resident data. -/
def bank (base N h : ℕ) :=
  let m := Walk.multiplierBits N h
  p base N h + 1 + reserve (padSize N h) m + m

variable {base N h src w : ℕ}

theorem dst_eq (base N : ℕ) : dst base N = base + 3*N*N := by
  rw [dst, Nat.mul_assoc]

theorem p_eq (base N h : ℕ) :
    p base N h = dst base N + 1 + 3*padSize N h*padSize N h := by
  rw [p, OutStream.zwtCount, Nat.add_assoc, Nat.mul_assoc]

theorem bank_eq (base N h : ℕ) :
    let P := padSize N h
    let m := Walk.multiplierBits N h
    bank base N h = p base N h + 1 + (22*m + 2)*(1 + 3*P*P) + m := by
  dsimp only [bank, reserve, OutStream.zwtCount]
  rw [Nat.mul_assoc 3]

/-- Relocation adds the same offset to every buffer, including the reserved bank. -/
theorem relocate (offset base N h : ℕ) :
    dst (offset+base) N = offset + dst base N ∧
    p (offset+base) N h = offset + p base N h ∧
    bank (offset+base) N h = offset + bank base N h := by
  simp only [bank, p, dst, Nat.add_assoc, and_self]

theorem base_le_dst (base N : ℕ) : base ≤ dst base N := Nat.le_add_right ..

theorem dst_lt_p (base N h : ℕ) : dst base N < p base N h := by
  rw [p, OutStream.zwtCount]
  omega

theorem tape_fits (base N h : ℕ) :
    p base N h + Walk.multiplierBits N h ≤ bank base N h := by
  dsimp only [bank]
  omega

theorem side_le_mult (N h : ℕ) : (padSize N h).size ≤ Walk.multiplierBits N h := by
  rw [WalkInit.multiplier_length]
  have := WalkState.side_bits (padSize N h)
  omega

theorem wire_fits (base N h : ℕ) :
    p base N h + VoteEnter.capacity (padSize N h) + Walk.multiplierBits N h ≤ bank base N h := by
  have inc := Nat.mul_le_mul_right (OutStream.zwtCount (padSize N h))
    (Nat.add_le_add_right (Nat.mul_le_mul_left 22 (side_le_mult N h)) 2)
  rw [VoteEnter.capacity_eq, pow_two]
  dsimp only [bank, reserve]
  unfold OutStream.zwtCount at *
  omega

theorem layout (low : 258 ≤ base) (N h : ℕ) :
    VoteEnter.Layout N (padSize N h) base (dst base N) (p base N h) (bank base N h) := by
  refine ⟨low, ?_, ?_, (Nat.le_add_right ..).trans (wire_fits base N h)⟩
  · rw [pow_two, dst]
  · rw [pow_two, p, OutStream.zwtCount, Nat.add_assoc]

theorem separate (base N h : ℕ) :
    apart base (3*(N*N)) (p base N h) (Walk.multiplierBits N h) :=
  .inl (dst_lt_p base N h).le

/-- Both uses of the shared buffer are disjoint from the encoded block and
the query fields. The caller's signed tables are below all three regions. -/
theorem disjoint (ordered : src + 3*(N*N) ≤ base) (h : ℕ) :
    let P := padSize N h
    let E := rg base (3*(N*N))
    let D := rg (dst base N) (OutStream.zwtCount P)
    let T := rg (p base N h) (Walk.multiplierBits N h)
    let W := rg (p base N h) (VoteEnter.capacity P)
    Disjoint (rg src (3*(N*N))) (E ∪ D ∪ (T ∪ W)) ∧ Disjoint E D ∧
    Disjoint (E ∪ D) (T ∪ W) := by
  have a := ordered.trans (base_le_dst base N)
  have b := a.trans (dst_lt_p base N h).le
  have c : base + 3*(N*N) ≤ p base N h := (dst_lt_p base N h).le
  dsimp only
  simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]
  exact ⟨⟨⟨apart_disjoint (.inl ordered), apart_disjoint (.inl a)⟩,
    apart_disjoint (.inl b), apart_disjoint (.inl b)⟩, apart_disjoint (.inl le_rfl),
    ⟨apart_disjoint (.inl c), apart_disjoint (.inl le_rfl)⟩,
    apart_disjoint (.inl c), apart_disjoint (.inl le_rfl)⟩

/-! ## Bit lengths, including relocation by an arbitrary base -/

open WalkFinish (product_size sum_size)

theorem dst_size (base N : ℕ) : (dst base N).size ≤ max base.size (2*N.size + 2) + 1 := by
  have a := product_size N N
  have b := product_size 3 (N*N)
  rw [show (3 : ℕ).size = 2 by decide] at b
  exact (sum_size base (3*(N*N))).trans (by omega)

theorem pad_sizes (N h : ℕ) :
    (padSize N h).size ≤ max N.size h.size + 3 ∧
    (Walk.multiplierBits N h).size ≤ max N.size h.size + 8 := by
  let j := (ShiftBlock.padArg N h).size
  have small : j ≤ max N.size h.size + 2 := by
    apply (Nat.size_le_size (Nat.sub_le (max 2 (max N h)) 1)).trans
    exact ShiftBlock.max_size (by change 2 ≤ _; omega) (ShiftBlock.max_size
      (by omega) (by omega))
  rw [ShiftBlock.pad_eq, Nat.size_pow, ShiftBlock.mult_eq]
  have ten := product_size j 10
  have three := sum_size h 3
  rw [show (10 : ℕ).size = 4 by decide] at ten
  rw [show (3 : ℕ).size = 2 by decide] at three
  have := Setup.size_self j
  change j + 1 ≤ _ ∧ (j * 10 + (h + 3)).size ≤ _
  exact ⟨by omega, (sum_size ..).trans (by omega)⟩

theorem count_size (P : ℕ) : (OutStream.zwtCount P).size ≤ 2*P.size + 3 := by
  have d := dst_size 1 P
  rw [show (1 : ℕ).size = 1 by decide] at d
  exact d.trans (by omega)

theorem reserve_size (P m : ℕ) : (reserve P m).size ≤ m.size + 2*P.size + 9 := by
  have a := product_size 22 m
  have b := sum_size (22*m) 2
  rw [show (22 : ℕ).size = 5 by decide] at a
  rw [show (2 : ℕ).size = 2 by decide] at b
  have := count_size P
  exact (product_size (22*m + 2) (OutStream.zwtCount P)).trans (by omega)

/-- The number of bits needed for the first guest address grows only
logarithmically in the dimension, the height and the starting address. -/
theorem bank_size (base N h : ℕ) :
    (bank base N h).size ≤ max base.size (3 * max N.size h.size + 23) + 5 := by
  let P := padSize N h
  let m := Walk.multiplierBits N h
  obtain ⟨hp, hm⟩ := pad_sizes N h
  change P.size ≤ _ at hp
  change m.size ≤ _ at hm
  have count := count_size P
  have field := dst_size base N
  have header : (p base N h).size ≤ max (dst base N).size (OutStream.zwtCount P).size + 1 :=
    sum_size ..
  have a := sum_size (p base N h) 1
  rw [show (1 : ℕ).size = 1 by decide] at a
  have b := reserve_size P m
  have c := sum_size (p base N h + 1) (reserve P m)
  exact (sum_size (p base N h + 1 + reserve P m) m).trans (by omega)

/-- Only addresses below the field array can be accessed by this prefix.
Larger addresses occur as arithmetic values in registers. -/
def window (base N w : ℕ) : Window :=
  ⟨258, dst base N, 3 * ShiftBlock.edgeWidth w N + 30, by decide⟩

theorem window_width (base N w : ℕ) :
    ShiftBlock.width w N ≤ ((window base N w).env 0).width := by
  simp only [ShiftBlock.width, window, Window.env]
  omega

theorem bank_width (small : h ≤ ShiftBlock.edgeWidth w N) (base : ℕ) :
    (bank base N h).size ≤ ((window base N w).env 0).width := by
  have a := Nat.size_le_size (base_le_dst base N)
  have b : N.size ≤ ShiftBlock.edgeWidth w N := by
    have := ShiftBlock.dim_size N
    unfold ShiftBlock.edgeWidth
    omega
  have c := (Setup.size_self h).trans small
  simp only [Window.env, window, Nat.max_zero]
  change _ ≤ 3 * ShiftBlock.edgeWidth w N + 30 + (dst base N).size + 2
  exact (bank_size base N h).trans (by omega)

#print axioms dst
#print axioms p
#print axioms bank
#print axioms layout
#print axioms disjoint
#print axioms bank_size
#print axioms bank_width

end CVPRelease.Dock
