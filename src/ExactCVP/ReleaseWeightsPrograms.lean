import Mathlib

/-!
# Executable cumulative sampling with a bounded supply of bits

All operations here use only naturals, finite indices, Booleans and options.
The equalities with finite sums and the probability laws are proved separately.
-/

namespace CVPRelease.Weights

/-- Sum of the integer weights, computed from left to right in index order. -/
def total : {N : ℕ} → (Fin N → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, A => A 0 + total (fun i => A i.succ)

/-- Scan with the cumulative mass of earlier entries in `base`.
The ticket must lie in the remaining half-open interval. -/
def scan : {N : ℕ} → (A : Fin N → ℕ) → (base t : ℕ) →
    base ≤ t → t < base + total A → Fin N
  | 0, _, _, _, lo, hi => (Nat.not_lt_of_ge lo hi).elim
  | _ + 1, A, base, t, _, hi =>
    if h : t < base + A 0 then 0
    else (scan (fun i => A i.succ) (base + A 0) t (Nat.le_of_not_lt h)
      (Nat.lt_of_lt_of_eq hi (Nat.add_assoc base (A 0) _).symm)).succ

/-- The first index whose inclusive cumulative weight strictly exceeds the ticket. -/
def ticket {N : ℕ} (A : Fin N → ℕ) (t : Fin (total A)) : Fin N :=
  scan A 0 t.val (Nat.zero_le _) (Nat.lt_of_lt_of_eq t.isLt (Nat.zero_add _).symm)

/-- Read a block of bits, most significant bit first. The empty block represents zero. -/
def word : {k : ℕ} → (Fin k → Bool) → ℕ
  | 0, _ => 0
  | k + 1, x =>
    let tail := word (fun i => x i.succ)
    if x 0 then 2 ^ k + tail else tail

/-- Exactly `r` blocks of the minimum width needed for the range below `m`. -/
abbrev Tape (m r : ℕ) := Fin r → Fin (Nat.clog 2 m) → Bool

/-- Return the first word below `m`, or `none` if all blocks were rejected. -/
def firstAccepted (m : ℕ) : {r : ℕ} → Tape m r → Option (Fin m)
  | 0, _ => none
  | _ + 1, bits =>
    if h : word (bits 0) < m then some ⟨word (bits 0), h⟩
    else firstAccepted m (fun i => bits i.succ)

/-- Sample with a user-specified deterministic fallback index on exhaustion. -/
def draw {N r : ℕ} (A : Fin N → ℕ) (fallback : Fin N) (bits : Tape (total A) r) : Fin N :=
  match firstAccepted (total A) bits with
  | some t => ticket A t
  | none => fallback

end CVPRelease.Weights
