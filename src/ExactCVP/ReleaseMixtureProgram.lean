import ExactCVP.ReleaseForced
import ExactCVP.ReleaseRange
import GDD.Prob.Product

/-! # One direction trial

The control flow and the coefficient arithmetic are independent of the probability
model. The word lengths are determined by the input exponent and the bin indices.
There is no request for a prime or for a primality test.
-/

namespace CVPRelease.Mixture

open GDD.External GDD.External.SD16

/-- Specialize `NeZero` using the numeral zero directly. This keeps the
executable definitions independent of proofs in the algebraic hierarchy. -/
abbrev PositiveModulus (p : ℕ) : Prop := @NeZero ℕ ⟨0⟩ p

/-- Operations used by one trial. A signed word consists of a sign bit and the
specified number of magnitude bits. The residue sampler accepts every positive modulus. -/
structure Draws (n : ℕ) (M : Type → Type) where
  pure : {α : Type} → α → M α
  map : {α β : Type} → (α → β) → M α → M β
  bind : {α β : Type} → M α → (α → M β) → M β
  word : (i : ℕ) → M (Fin (Nat.pow 2 i))
  signedWord : (j : ℕ) → M (Bool × Fin (Nat.pow 2 j))
  residues : (p : ℕ) → [PositiveModulus p] → M (GFH.Residues n p)

/-- A conditional coefficient sampler, indexed by all positive moduli. -/
abbrev Kernel (n : ℕ) (M : Type → Type) :=
  (p : ℕ) → [PositiveModulus p] → GFH.Residues n p → M (Coeff n)

variable {n : ℕ} {M : Type → Type} (d : Draws n M)

/-- Run the one-call reduction on this residue. Its coprimality check decides
whether the supplied service is called. -/
def serviceKernel (B : Forced.RatMatrix n) (S : Forced.RatMatrix n → M (Coeff n)) :
    Kernel n M :=
  fun _ _ z => Forced.program B z d.pure d.map S

/-- The multiplier draw follows the direction draw and uses only the second bin.
A rejected pivot produces the zero coefficient through the same multiplication. -/
def branch (K : Kernel n M) (j p : ℕ) [PositiveModulus p] : M (Coeff n) :=
  d.bind (d.residues p) fun z =>
    d.bind (K p z) fun c =>
      d.map (fun s => Forced.scale (Range.signedCandidate j s) c) (d.signedWord j)

/-- The half-open dyadic interval never contains zero, even for width zero. -/
theorem candidate_pos (i : ℕ) (t : Fin (Nat.pow 2 i)) : 0 < Range.candidate i t :=
  Nat.add_pos_left (Nat.two_pow_pos i) t.val

/-- Draw the offset for a valid pair of bins. -/
def inRange (K : Kernel n M) (i j : ℕ) : M (Coeff n) :=
  d.bind (d.word i) fun t =>
    letI : PositiveModulus (Range.candidate i t) := ⟨Nat.ne_of_gt (candidate_pos i t)⟩
    branch d K j (Range.candidate i t)

/-- Padding is explicit failure. The first valid index is shifted by 16 and
the second is the magnitude exponent. -/
def atBins (K : Kernel n M) (H : ℕ) (u v : Fin (Range.binCount H)) :
    M (Option (Coeff n)) :=
  if u.val ≤ H ∧ v.val ≤ H then d.map some (inRange d K (u.val + 16) v.val)
  else d.pure none

/-- Two independent padded words select the bins. No target data enter this code. -/
def run (K : Kernel n M) (H : ℕ) : M (Option (Coeff n)) :=
  d.bind (d.word (Nat.clog 2 (H + 1))) fun u =>
    d.bind (d.word (Nat.clog 2 (H + 1))) fun v => atBins d K H u v

/-- One complete trial with the same rational solver for all calls. -/
def program (B : Forced.RatMatrix n) (S : Forced.RatMatrix n → M (Coeff n)) (H : ℕ) :
    M (Option (Coeff n)) :=
  run d (serviceKernel d B S) H

/-- Coefficient-only convention for clients that use zero as the failure value. -/
def orZero (c : Option (Coeff n)) : Coeff n :=
  c.getD (fun _ => 0)

end CVPRelease.Mixture
