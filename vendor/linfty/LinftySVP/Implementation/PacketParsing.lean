module

public import LinftySVP.Preprocessing.NatEncoding
public import LinftySVP.Algorithm.StructuredEffects
public import LinftySVP.Algorithm.Specification
public import FastersvpLean.GDD26.A4MathCompletion

@[expose] public section


/-!
# Charged parsing of the frozen tagged encoding

The parser reads the next self-delimiting natural field from the runtime
cursor in cell 1 and returns its value in cell 0. Its source is independent
of the value, packet base, prefix, and suffix. Only cells 0--7 are written.
The original packet is read in place; no mathematical decoder executes.
-/

noncomputable section

namespace LinftySVP.Implementation.PacketParsing

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Returning
open FasterSVP.GDD26 (encNat bitsToNat)

def tag (b : Bool) : ℤ := if b then 2 else 1

/-- A physical tagged stream, without a second packet header. -/
def StreamAt (m : Memory) (cursor : ℕ) (x : List Bool) : Prop :=
  ∀ i : Fin x.length, m (cursor + i.val) = tag x[i]

theorem StreamAt.head {m : Memory} {p : ℕ} {b : Bool} {x : List Bool}
    (h : StreamAt m p (b :: x)) : m p = tag b := by
  simpa using h 0

theorem StreamAt.tail {m : Memory} {p : ℕ} {b : Bool} {x : List Bool}
    (h : StreamAt m p (b :: x)) : StreamAt m (p + 1) x := by
  intro i
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h i.succ

def pairs (bs : List Bool) : List Bool := Preprocessing.NatEncoding.pairs bs

/-! ## Closed bit-time, from the numeric input and physical cursor alone -/

/-! ## Signed fields reuse the same charged natural parser -/

theorem StreamAt.suffix {m : Memory} {p : ℕ} (a b : List Bool)
    (h : StreamAt m p (a ++ b)) : StreamAt m (p + a.length) b := by
  intro i
  let j : Fin (a ++ b).length := ⟨a.length + i.val, by simp⟩
  simpa [j, List.getElem_append_right, Nat.add_assoc] using h j

/-! ## Rational fields: canonical physical numerator and positive denominator -/

end LinftySVP.Implementation.PacketParsing
