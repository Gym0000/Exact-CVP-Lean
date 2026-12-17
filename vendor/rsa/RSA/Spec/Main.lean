module

public import LinftySVP.Algorithm.Specification

/-!
# Specification of Theorem 1.1 (IACR ePrint 2026/1478, version 2)

*Provable Recovery of RSA Private Exponents below N^{11/42−ε}*, Theorem 1.1: for fixed `ε > 0`, balanced RSA
(`p < q < 2p`) with `e = Θ(N)` and `d ≤ N^{11/42−ε}` can be factored from `(N, e)` in deterministic polynomial
time.

This file states the target on the log-cost RAM (`FasterSVP.RAM`) and bit-buffer interface
(`LinftySVP.Algorithm.loadBits` / `readBits` / `EveryExecution`):

* `ε ∈ ℚ`, and the small-exponent bound is stated in exact integer form (`SmallD`);
* `e = Θ(N)` is expressed by `c · N ≤ e` for a positive rational `c`; validity gives `e < φ(N) < N`;
* the program is fixed before `ε` and `c`. Its transition parameter is the constant `K = 121`;
* the output buffer is the canonical encoding of `(p, q, d)`, with `p < q` and `d` the least positive
  inverse of `e` modulo `φ(N) = (p − 1)(q − 1)`;
* the program text has no `randBit`, and every execution halts with the required output and resource bounds;
* time and space share a polynomial bound; the space bound follows from
  `LinftySVP.Algorithm.SpaceFromTime`;
* only valid inputs carry these requirements. The input size is the bit-string length,
  `2 · (Nat.size N + Nat.size e) + 2`.

`SmallD` and `NoRandom` have computable decidability instances. The final program is checked separately:
`RSASpec` itself uses `Classical.choice`, so checking only the theorem's axioms would not establish that the
program is axiom-free. `rsaProgram` is an ordinary computable definition, and its axiom report is empty.
-/

@[expose] public section

namespace RSA.Spec

open LinftySVP.Algorithm FasterSVP.GDD26

/-- Euler's totient of `N = p q` for distinct primes `p`, `q`. -/
def phi (p q : ℕ) : ℕ := (p - 1) * (q - 1)

/-- `d ≤ N^(11/42 − ε)` in integer form. Writing `ε = a / b` in lowest terms (`a = ε.num`, `b = ε.den`), the
real inequality is equivalent, for `N ≥ 1` and `ε > 0`, to `d^(42 b) · N^(42 a) ≤ N^(11 b)`. This form needs no
natural-number subtraction, so it stays exact when `ε ≥ 11/42` (see `RSA.SpecFacts.Arithmetic` for the
`Real.rpow` equivalence). It is used only under `0 < ε`, which `RSASpec` supplies;
then `ε.num.toNat` is the numerator. -/
def SmallD (ε : ℚ) (N d : ℕ) : Prop :=
  d ^ (42 * ε.den) * N ^ (42 * ε.num.toNat) ≤ N ^ (11 * ε.den)

instance instDecidableSmallD (ε : ℚ) (N d : ℕ) : Decidable (SmallD ε N d) :=
  inferInstanceAs (Decidable (_ ≤ _))

/-- The program text has no `randBit` instruction: a finite, decidable check of the instruction list. Every
execution of such a program is then deterministic (one-point distributions). -/
def NoRandom (P : Program) : Prop :=
  P.all (fun | .randBit _ => false | _ => true) = true

instance instDecidableNoRandom (P : Program) : Decidable (NoRandom P) :=
  inferInstanceAs (Decidable (P.all _ = true))

noncomputable section

open Classical in
/-- The private exponent: the least positive `d` with `e * d ≡ 1 (mod φ(N))`, and `0` if there is none
(which never happens for valid inputs, where `e` is coprime to `φ(N) ≥ 2`). -/
def privExp (p q e : ℕ) : ℕ :=
  if h : ∃ d, 0 < d ∧ e * d ≡ 1 [MOD phi p q] then Nat.find h else 0

/-- The inputs covered by Theorem 1.1 for the parameters `ε` and `c`: balanced primes, a public exponent
`1 < e < φ(N)` coprime to `φ(N)` with `e ≥ c · N`, and a small private exponent. The positivity of `ε` and `c`
is part of `RSASpec`, not of this predicate. -/
def Valid (ε c : ℚ) (p q e : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * p ∧
    1 < e ∧ e < phi p q ∧ Nat.Coprime e (phi p q) ∧
    c * ((p * q : ℕ) : ℚ) ≤ e ∧ SmallD ε (p * q) (privExp p q e)

/-- The input string: the self-delimiting codes of `N` and `e` (linfty's `encNat`). -/
def encodeInput (N e : ℕ) : List Bool := encNat N ++ encNat e

/-- The input size is the length of the input string, as in linfty's `inputSize`. -/
def inputSize (N e : ℕ) : ℕ := (encodeInput N e).length

/-- The canonical output string of a triple. -/
def encodeOutput (p q d : ℕ) : List Bool := encNat p ++ encNat q ++ encNat d

/-- The required output for the instance `(p, q, e)`: the declared buffer (linfty's buffer ABI) is well formed
and holds exactly the canonical code of `(p, q, d)`. Only the declared buffer is observed. -/
def LegalOutput (p q e : ℕ) (m : Memory) : Prop :=
  WellFormedBuffer m ∧ readBits m = encodeOutput p q (privExp p q e)

/-- **Theorem 1.1**, as a property of one fixed RAM program `P`: `P` uses no randomness, and for every `ε > 0` and
`c > 0` there are constants `C ≥ 1` and `k` such that on every valid input every execution of `P` halts within
time and space `C · (inputSize + 1)^k` with the legal output. -/
def RSASpec (P : Program) : Prop :=
  NoRandom P ∧ ∀ ε c : ℚ, 0 < ε → 0 < c →
    ∃ C k : ℕ, 1 ≤ C ∧ ∀ p q e : ℕ, Valid ε c p q e →
      let bound := C * (inputSize (p * q) e + 1) ^ k
      EveryExecution P (encodeInput (p * q) e) bound bound bound (LegalOutput p q e)

end

end RSA.Spec
