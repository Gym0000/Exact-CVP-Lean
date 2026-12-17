import LinftySVP.Algorithm.Specification
import CVPBase.Encoding.Integer
import CVP.UniformRate
import CVPBase.Arithmetic.SquaredDistance
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic

/-!
# The public, stand-alone RAM obligations of the CVP reduction

No algorithm is postulated here. The two solver interfaces quantify over ordinary
closed programs on the same sparse machine as the desired conclusion.
-/

namespace CVPRelease.Spec

open LinftySVP.Algorithm CVPBase.Distance CVP.Parameters
open scoped ENNReal

abbrev Basis (m n : ℕ) := Matrix (Fin m) (Fin n) ℚ
abbrev Coeff (n : ℕ) := Fin n → ℤ
abbrev Edge (n : ℕ) := Fin n → Fin n → ℤ

variable {m n : ℕ}

/-- The rational pairs use canonical numerator and positive denominator. -/
def fractions (qs : List ℚ) : List ℤ := qs.flatMap fun q => [q.num, ↑q.den]

def rows {α : Type} (A : Fin m → Fin n → α) : List α :=
  (List.ofFn fun i => List.ofFn (A i)).flatten

def basisFields (B : Basis m n) : List ℤ := [(m : ℤ), (n : ℤ)] ++ fractions (rows B)

def svpBits (B : Basis m n) := CVPBase.Encoding.encode (basisFields B)

def cvpBits (B : Basis m n) (t : Fin m → ℚ) :=
  CVPBase.Encoding.encode (basisFields B ++ fractions (List.ofFn t))

def zwtBits (A B C : Edge n) :=
  CVPBase.Encoding.encode ([(n : ℤ)] ++ rows A ++ rows B ++ rows C)

/-- A nonempty reply. A single false bit means failure, even in rank zero. -/
def answer (z : Coeff n) := true :: CVPBase.Encoding.encode (List.ofFn z)

def Stores (m : Memory) (bits : List Bool) : Prop :=
  WellFormedBuffer m ∧ readBits m = bits

def CVPOutput (n : ℕ) (u : Memory) : Prop :=
  Stores u [false] ∨ ∃ z : Coeff n, Stores u (answer z)

def Nearest (B : Basis m n) (t : Fin m → ℚ) (z : Coeff n) : Prop :=
  ∀ y, squared B t z ≤ squared B t y

def Shortest (B : Basis m n) (z : Coeff n) : Prop :=
  z ≠ 0 ∧ ∀ y, y ≠ 0 → squared B 0 z ≤ squared B 0 y

def Zero (A B C : Edge n) : Prop := ∃ i j k, A i j + B j k + C i k = 0

def Bounded (A : Edge n) : Prop := ∀ i j, (A i j).natAbs ≤ n ^ 11

noncomputable section

/-- The very same distribution pays both charges and supplies the answer.
One extra observation permits the machine's absorbing fall-through case. -/
def Trial (P : Program) (input : List Bool) (T : ℕ) (total correct : Memory → Prop) : Prop :=
  EveryExecution P input (T + 1) T T total ∧
    (2 : ℝ≥0∞) / 3 ≤ (execute P input (T + 1)).toOuterMeasure {s | correct s.mem}

theorem Trial.later {P : Program} {x : List Bool} {T U : ℕ} {ok good : Memory → Prop}
    (h : Trial P x T ok good) (le : T ≤ U) : Trial P x U ok good := by
  have eq : execute P x (T + 1) = execute P x (U + 1) :=
    (run_fuel_independent P (init (loadBits x)) (Nat.succ_le_succ le)
      (fun s hs => (h.1 s hs).1)).symm
  refine ⟨?_, ?_⟩
  · intro s hs
    rw [← eq] at hs
    obtain ⟨halted, ht, hp, ho⟩ := h.1 s hs
    exact ⟨halted, ht.trans le, hp.trans le, ho⟩
  · rw [← eq]
    exact h.2

/-- A standalone solver. No caller context, auxiliary table or distribution
of a successful answer is supplied. On an error path the output may be junk. -/
def ExactSVP (S : Program) (ρ : ℝ) : Prop :=
  ∃ T : Cost, HasRate T ρ ∧ ∀ (m n : ℕ) (B : Basis m n),
    0 < n → LinearIndependent ℚ B.col →
    Trial S (svpBits B) (T n (svpBits B).length) (fun _ => True)
      (fun u => ∃ z, Stores u (answer z) ∧ Shortest B z)

/-- Decision only. No witnesses and no large-weight oracle are assumed.
The first two matrices are AB and BC. The last one is AC. -/
def Triangle (Z : Program) (δ : ℝ) : Prop :=
  ∃ (T : ℕ → ℕ) (K : ℕ), 0 < K ∧
    (∀ n : ℕ, 2 ≤ n → (T n : ℝ) ≤ K * (n : ℝ) ^ ((3 : ℝ) - δ)) ∧
    ∀ (n : ℕ) (A B C : Edge n), 2 ≤ n → Bounded A → Bounded B → Bounded C →
      Trial Z (zwtBits A B C) (T n) (fun _ => True)
        (fun u => ∃ b : Bool, Stores u [b] ∧ (b = true ↔ Zero A B C))

/-- Rank is the original column count. Time, sparse peak space and the
degree of the input polynomial are uniform in the entire input. -/
def ExactCVP (P : Program) (τ : ℝ) : Prop :=
  ∃ T : Cost, HasRate T τ ∧ ∀ (m n : ℕ) (B : Basis m n) (t : Fin m → ℚ),
    LinearIndependent ℚ B.col →
    Trial P (cvpBits B t) (T n (cvpBits B t).length) (CVPOutput n)
      (fun u => ∃ z, Stores u (answer z) ∧ Nearest B t z)

/-- The implementation must be a code builder. Its arguments are two
fixed integer parameters and the actual instruction lists of both solvers. -/
abbrev Builder := Schedule → Program → Program → Program

def Reduction (compile : Builder) : Prop :=
  ∀ ρ δ : ℝ, ρ < 1 → 0 < δ → ∃ (c : Schedule) (τ : ℝ), Fits c ρ δ ∧ τ < 1 ∧
    ∀ S Z : Program, ExactSVP S ρ → Triangle Z δ → ExactCVP (compile c S Z) τ

/-- A target proposition, not yet an inhabitant. -/
def Theorem12 : Prop := ∃ compile : Builder, Reduction compile

def Theorem11 : Prop := ∃ (P : Program) (τ : ℝ), τ < 1 ∧ ExactCVP P τ

theorem instantiate {ρ δ : ℝ} {S Z : Program} (h : Theorem12)
    (hρ : ρ < 1) (hδ : 0 < δ) (hs : ExactSVP S ρ) (hz : Triangle Z δ) :
    Theorem11 := by
  obtain ⟨compile, hc⟩ := h
  obtain ⟨c, τ, _, ht, build⟩ := hc ρ δ hρ hδ
  exact ⟨compile c S Z, τ, ht, build S Z hs hz⟩

end
end CVPRelease.Spec
