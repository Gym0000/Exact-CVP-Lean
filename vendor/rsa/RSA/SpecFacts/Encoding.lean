module

public import RSA.Spec.Main
import LinftySVP.Preprocessing.NatEncoding

public section

namespace RSA.SpecFacts

open RSA.Spec FasterSVP.GDD26
open LinftySVP.Algorithm hiding LegalOutput inputSize

/-- Decode three natural-number fields and require the third field to end the buffer. -/
@[expose] def decodeTriple (x : List Bool) : Option (ℕ × ℕ × ℕ) := do
  let (p, rest) ← decNat x
  let (q, rest) ← decNat rest
  let (d, rest) ← decNat rest
  if rest = [] then pure (p, q, d) else none

theorem decodeTriple_append (p q d : ℕ) (tail : List Bool) :
    decodeTriple (encodeOutput p q d ++ tail) =
      if tail = [] then some (p, q, d) else none := by
  simp [decodeTriple, encodeOutput, List.append_assoc, decNat_encNat]

theorem inputSize_exact (N e : ℕ) : inputSize N e = 2 * (N.size + e.size) + 2 := by
  simp [inputSize, encodeInput, LinftySVP.Preprocessing.NatEncoding.encNat_length,
    Nat.size_eq_bits_len]
  omega

end RSA.SpecFacts
