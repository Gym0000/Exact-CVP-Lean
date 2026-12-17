import ExactCVP.ReleaseReverseRAMZero

/-! # Memory map, caller registers and operand widths -/

namespace CVPRelease.ReverseRAM

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives
open CenterBits
open ScalarBounds (tapeBound ratBits)
open IntegerReverse (program before tapeBits)

/-- Base addresses of the four arrays. -/
structure Bases where
  rows : ℕ
  vec : ℕ
  qs : ℕ
  src : ℕ

/-- Only the writable prefix must be separate from the read-only inputs.
The row, width, suffix and tape views may share consistent words. -/
structure Separate (a : Bases) (n k w p : ℕ) : Prop where
  rowsHigh : 256 < a.rows
  vecHigh : 256 < a.vec
  qsHigh : 256 < a.qs
  srcHigh : 257 < a.src
  rowsApart : Disjoint (rg a.vec k) (rg a.rows (k*(2+2*n)))
  qsApart : Disjoint (rg a.vec k) (rg a.qs (2*k))
  tapeApart : Disjoint (rg a.vec k) (rg a.src (tapeBits k w p))

structure Layout (W : Window) (a : Bases) (n k w p H Y : ℕ) : Prop
    extends Separate a n k w p where
  rowsEnd : a.rows + k*(2+2*n) ≤ W.hi
  vecEnd : a.vec + n ≤ W.hi
  qsEnd : a.qs + 2*k ≤ W.hi
  srcEnd : a.src + tapeBits k w p ≤ W.hi
  wide : width n H Y p ≤ W.width

/-- No scratch array and no space proportional to the child table. -/
def window (a : Bases) (n k w p H Y : ℕ) : Window :=
  ⟨258, max (max (a.rows + k*(2+2*n)) (a.vec+n))
    (max (a.qs+2*k) (a.src+tapeBits k w p)), width n H Y p, Nat.le_refl _⟩

/-- The row cursor may already have advanced. The counter is the number
of remaining coordinates at loop entry and the index inside the body. -/
structure Registers (a : Bases) (n row left w p : ℕ) (m : Memory) : Prop where
  dim : m 248 = (n : ℤ)
  rowPtr : m 249 = (row : ℤ)
  vecPtr : m 250 = (a.vec : ℤ)
  count : m 251 = (left : ℤ)
  qsPtr : m 252 = (a.qs : ℤ)
  tapePtr : m 253 = (a.src : ℤ)
  stride : m 254 = (tapeBound w p : ℤ)
  prec : m 255 = (p : ℤ)

variable {a : Bases} {n k w p H Y row left : ℕ} {m u : Memory} {W : Window}

theorem Registers.move (h : Registers a n row left w p m) {row' left' : ℕ}
    (keep : ∀ j, 248 ≤ j → j ≤ 255 → j ≠ 249 → j ≠ 251 → u j = m j)
    (hr : u 249 = (row' : ℤ)) (hc : u 251 = (left' : ℤ)) :
    Registers a n row' left' w p u :=
  ⟨(keep 248 (by decide) (by decide) (by decide) (by decide)).trans h.dim, hr,
    (keep 250 (by decide) (by decide) (by decide) (by decide)).trans h.vecPtr, hc,
    (keep 252 (by decide) (by decide) (by decide) (by decide)).trans h.qsPtr,
    (keep 253 (by decide) (by decide) (by decide) (by decide)).trans h.tapePtr,
    (keep 254 (by decide) (by decide) (by decide) (by decide)).trans h.stride,
    (keep 255 (by decide) (by decide) (by decide) (by decide)).trans h.prec⟩

theorem Registers.frame (h : Registers a n row left w p m)
    (keep : ∀ j, 248 ≤ j → j ≤ 255 → u j = m j) : Registers a n row left w p u :=
  h.move (fun j lo hi _ _ => keep j lo hi)
    ((keep 249 (by decide) (by decide)).trans h.rowPtr)
    ((keep 251 (by decide) (by decide)).trans h.count)

theorem tight (b : Separate a n k w p) (H Y : ℕ) :
    Layout (window a n k w p H Y) a n k w p H Y :=
  ⟨b, (le_max_left ..).trans (le_max_left ..), (le_max_right ..).trans (le_max_left ..),
    (le_max_left ..).trans (le_max_right ..), (le_max_right ..).trans (le_max_right ..), le_rfl⟩

theorem row_range (rows n : ℕ) (i : Fin k) :
    rows ≤ rowAt rows n k (i.val+1) ∧
      rowAt rows n k (i.val+1) + (2+2*n) ≤ rows + k*(2+2*n) := by
  rw [← rowAt_step rows n i]
  exact ⟨Nat.le_add_right .., Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le ..)) _⟩

namespace Layout

variable (b : Layout W a n k w p H Y)
include b

theorem room : 256 < W.hi := by have := b.vecHigh; have := b.vecEnd; omega
theorem count : k ≤ W.hi := by have := b.qsEnd; omega

theorem atRow (i : Fin k) : CenterRAM.Layout W (rowAt a.rows n k (i.val+1)) a.vec n := by
  obtain ⟨lo, hi⟩ := row_range a.rows n i
  exact ⟨b.rowsHigh.trans_le lo, by rw [Nat.add_assoc]; exact hi.trans b.rowsEnd,
    fun _ => ⟨b.vecHigh, b.vecEnd⟩⟩

theorem center : Y + centerGrowth n H p ≤ (W.env 0).width :=
  ((CenterRAM.scalar_wide _ _).trans b.wide).trans (by simp [Window.env]; omega)

theorem output : Y + outputGrowth n H p ≤ (W.env 0).width :=
  le_trans (by unfold centerGrowth; omega) b.center

theorem field : H ≤ (W.env 0).width := (field_le_center ..).trans b.center

theorem precision : addressBits p ≤ (W.env 0).width := by
  have h := (ScalarLoop.setup_le (Y + centerGrowth n H p) p).trans b.wide
  unfold Setup.wordBound at h
  exact (Nat.size_le.mpr (Nat.lt_two_pow_self (n := p))).trans (by simp [Window.env]; omega)

theorem pair (i : Fin k) : a.qs + 2*i.val + 1 < W.hi := by have := b.qsEnd; omega

theorem chunk (i : Fin k) : a.src + i.val*tapeBound w p + tapeBound w p ≤ W.hi := by
  rw [Nat.add_assoc, ← Nat.succ_mul]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ i.isLt) _).trans b.srcEnd

end Layout

#print axioms window
#print axioms tight

end CVPRelease.ReverseRAM
