module

public import LinftySVP.Algorithm.StructuredSpec
public import LinftySVP.Algorithm.StructuredMemory
public import LinftySVP.Algorithm.StructuredEffects
public import LinftySVP.Algorithm.StructuredSpec
public import LinftySVP.Algorithm.StructuredMemory
public import LinftySVP.Implementation.RepresentationBounds
public import LinftySVP.Algorithm.SpaceFromTime
public import FastersvpLean.GDD26.EncodingLemmas

@[expose] public section


/-!
# A fixed source encoder for canonical natural-number packets

The source takes a natural number in cell 0 and a destination address in cell 1.
Cells 2--7 are scratch (7 is compiler control).  The destination starts at 8 or
later.  Each loop iteration divides the actual cell 0 by two and writes the
next two tagged bits.  Mathematical lists occur only in the correctness
invariant; no source instruction executes a list or an encoding function.

This independent consumer module does not import or change the Word-RAM
backend.  Its public execution is the existing structured returning contract.
-/

noncomputable section

namespace LinftySVP.Preprocessing.NatEncoding

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Returning

def pairs (bs : List Bool) : List Bool := bs.flatMap fun b => [true, b]

@[simp] theorem pairs_length (bs : List Bool) : (pairs bs).length = 2 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs _ => simp [pairs]; omega


@[simp] theorem encNat_length (n : ℕ) :
    (FasterSVP.GDD26.encNat n).length = 2 * n.bits.length + 1 := by
  change (pairs n.bits ++ [false]).length = _
  simp

theorem encNat_eq (n : ℕ) : FasterSVP.GDD26.encNat n = pairs n.bits ++ [false] := rfl

theorem bits_cons (n : ℕ) (hn : 0 < n) :
    n.bits = decide (n % 2 = 1) :: (n / 2).bits := by
  by_cases h : n % 2 = 1
  · have he : n = 2 * (n / 2) + 1 := by omega
    rw [he, Nat.bit1_bits]
    congr 1
    · simp [← he, h]
    · congr 1; omega
  · have he : n = 2 * (n / 2) := by omega
    have hb := Nat.bit0_bits (n / 2) (by omega)
    rw [← he] at hb
    simpa [h] using hb

theorem bits_length_pos (n : ℕ) : 0 < n.bits.length ↔ 0 < n := by
  constructor
  · intro h
    by_contra hn
    have : n = 0 := by omega
    simp [this] at h
  · intro h
    rw [bits_cons n h]
    simp








/-! ## Closed bit costs from the concrete numeric input and destination -/

end LinftySVP.Preprocessing.NatEncoding
