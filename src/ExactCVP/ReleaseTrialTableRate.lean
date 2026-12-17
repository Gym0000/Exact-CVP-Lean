import ExactCVP.ReleaseTrialGate
import ExactCVP.ReleaseTurnTable
import ExactCVP.ReleaseJoinEnvelope
import ExactCVP.ReleaseFlagStage

/-!
# Pricing the physical trial table from the original input

The two dimensions count filtered occurrences. The numerical product occurs
once in the loop bound. The machine width uses the binary length of the
repetition count even when the product vanishes.
-/
namespace CVPRelease.TrialTable

open CVP.Parameters (Schedule Cost Fits HasRate cold hot labels beta alpha)
open Spec (Basis cvpBits)
open Greedy (replay Tapes)
open GridSwitch (listAt upperBase next)
open LinkRate (rank_rate const_rate scale_rate mul_zero_rate)
open InputBounds (W)
open TurnTable (count ticks inputBits timeBudget)

variable {m n L X : ℕ} {A : Basis m n} {t : Fin m → ℚ} {x : Tapes n}
    {c : Schedule} {ρ δ : ℝ}

def coldPairs (B : Basis m n) (c : Schedule) := listAt B (cold c n)
def hotPairs (B : Basis m n) (c : Schedule) := listAt B (hot c n)
def copies (c : Schedule) (n : ℕ) := GridSolve.blockSize c n * 4

def total (B : Basis m n) (c : Schedule) :=
  count (coldPairs B c).length (hotPairs B c).length (copies c n)

def duration (B : Basis m n) (c : Schedule) :=
  ticks (coldPairs B c).length (hotPairs B c).length (copies c n)

def bits (B : Basis m n) (c : Schedule) (X : ℕ) :=
  inputBits X (coldPairs B c).length (upperBase B c X) (hotPairs B c).length
    (copies c n) (next B c X)

def charge (B : Basis m n) (c : Schedule) (X pc : ℕ) :=
  timeBudget (total B c) (bits B c X) pc.size

theorem lengths (B : Basis m n) (c : Schedule) :
    (coldPairs B c).length = (GridSolve.positions B (cold c n)).length ∧
    (hotPairs B c).length = (GridSolve.positions B (hot c n)).length :=
  ⟨TurnTable.accepted_length .., TurnTable.accepted_length ..⟩

theorem total_eq (B : Basis m n) (c : Schedule) :
    total B c = (GridSolve.positions B (cold c n)).length + 1 +
      JoinEnvelope.repetitions B c := by
  rw [total, count, (lengths B c).1, (lengths B c).2, Nat.mul_assoc]
  rfl

theorem duration_eq (B : Basis m n) (c : Schedule) :
    duration B c = 24 + 15*(coldPairs B c).length + 20*JoinEnvelope.repetitions B c := by
  rw [duration, TurnTable.ticks_eq, (lengths B c).1, (lengths B c).2, Nat.mul_assoc]
  rfl

theorem copies_pos (c : Schedule) (n : ℕ) : 0 < copies c n := by
  rw [copies, GridArgs.pair_count]
  positivity

theorem copies_bits (c : Schedule) (n : ℕ) : (copies c n).size ≤ n+9 := by
  rw [copies, GridArgs.pair_count]
  have h := TurnTable.prod_size 128 (2 ^ labels c n)
  rw [Nat.size_pow, show (128 : ℕ).size = 8 by decide] at h
  have := GridArgs.nested c n
  omega

/-- All four array ports fit below the frontier, including empty arrays. -/
theorem layout (B : Basis m n) (c : Schedule) (X : ℕ) :
    X + 2*(coldPairs B c).length = upperBase B c X ∧
    upperBase B c X + 2*(hotPairs B c).length = next B c X := ⟨rfl,rfl⟩

def capacity (c : Schedule) : Cost := fun n L => W L * copies c n + 1
def width (c : Schedule) : Cost := fun n L => 5 * FilterPrice.pointers c n L + n + 9
def pointers (c : Schedule) : Cost := fun n L => width c n L + 8
def price (c : Schedule) (pc : ℕ) : Cost := fun n L =>
  timeBudget (capacity c n L) (width c n L) pc.size

/-- Charge direct occurrences only once, without division by the hot length. -/
theorem total_le (full : LinearIndependent ℚ A.col) (t : Fin m → ℚ) (x : Tapes n)
    (c : Schedule) : total (replay A x n).basis c ≤ capacity c n (cvpBits A t).length := by
  have original := InputBounds.input full t
  have bound := (original.beforeTables (original.state x n)).grid.walk c
  dsimp only at bound
  have prod (xs ys : List ℚ) : (xs.product ys).length = xs.length * ys.length :=
    List.length_product xs ys
  rw [prod] at bound
  have h := Nat.mul_le_mul_right (copies c n) bound
  rw [Nat.add_mul] at h
  have le := Nat.le_mul_of_pos_right (GridSolve.positions (replay A x n).basis (cold c n)).length
    (copies_pos c n)
  rw [total, count, (lengths _ _).1, (lengths _ _).2, capacity]
  omega

theorem bits_le (B : Basis m n) (cap : (next B c X).size ≤ FilterPrice.pointers c n L) :
    bits B c X ≤ width c n L := by
  obtain ⟨left,right⟩ := layout B c X
  have small (i : ℕ) (hi : i ≤ next B c X) := (Nat.size_le_size hi).trans cap
  have := small X (by omega)
  have := small (upperBase B c X) (by omega)
  have := small (coldPairs B c).length (by omega)
  have := small (hotPairs B c).length (by omega)
  have := copies_bits c n
  simp only [bits, inputBits, DenomRAM.addrLen_eq, width]
  change X.size + (coldPairs B c).length.size + (upperBase B c X).size +
    (hotPairs B c).length.size + (copies c n).size + (next B c X).size ≤ _
  omega

theorem next_bits (B : Basis m n) (cap : (next B c X).size ≤ FilterPrice.pointers c n L) :
    (next B c X + 3*total B c).size ≤ pointers c n L := by
  have h := TurnTable.window_bits X (coldPairs B c).length (upperBase B c X)
    (hotPairs B c).length (copies c n) (next B c X)
  exact (Nat.size_le_size (Nat.le_add_left ..)).trans
    (h.trans (Nat.add_le_add_right (bits_le B cap) _))

theorem charge_le (full : LinearIndependent ℚ A.col) (pc : ℕ)
    (cap : (next (replay A x n).basis c X).size ≤ FilterPrice.pointers c n (cvpBits A t).length) :
    charge (replay A x n).basis c X pc ≤ price c pc n (cvpBits A t).length := by
  have h := total_le full t x c
  have g := bits_le _ cap
  simp only [charge, price, timeBudget]
  gcongr

theorem capacity_rate (fit : Fits c ρ δ) : HasRate (capacity c) (beta c) := by
  have per : HasRate (fun n _ => copies c n) (beta c) :=
    mul_zero_rate (scale_rate 32 (JoinEnvelope.labels_rate fit)) (const_rate 4)
  have r := InputBounds.W_rate.mul per
  rw [zero_add] at r
  exact r.add ((const_rate 1).raise (fit.margins.saving.trans fit.margins.order.1).le)

theorem width_rate (fit : Fits c ρ δ) : HasRate (width c) 0 :=
  ((scale_rate 5 (FilterPrice.pointers_rate fit)).add rank_rate).add (const_rate 9)

theorem pointers_rate (fit : Fits c ρ δ) : HasRate (pointers c) 0 :=
  (width_rate fit).add (const_rate 8)

theorem sharp (fit : Fits c ρ δ) (pc : ℕ) : HasRate (price c pc) (beta c) := by
  have d := ((width_rate fit).add (const_rate pc.size)).add (const_rate 10)
  have q := d.add (const_rate 3)
  have unit := ((const_rate 1).add (scale_rate 3 d)).add (mul_zero_rate q q)
  have nonneg := (fit.margins.saving.trans fit.margins.order.1).le
  have r := unit.mul (scale_rate 20 ((capacity_rate fit).add ((const_rate 1).raise nonneg)))
  rw [zero_add] at r
  exact r

theorem rate (fit : Fits c ρ δ) (pc : ℕ) : HasRate (price c pc) (1-alpha c) :=
  (sharp fit pc).raise (by linarith only [fit.margins.trials, fit.gamma_bounds.2])

#print axioms coldPairs
#print axioms hotPairs
#print axioms copies
#print axioms total
#print axioms duration
#print axioms bits
#print axioms charge
#print axioms capacity
#print axioms width
#print axioms pointers
#print axioms price
#print axioms total_eq
#print axioms duration_eq
#print axioms total_le
#print axioms bits_le
#print axioms next_bits
#print axioms charge_le
#print axioms pointers_rate
#print axioms sharp
#print axioms rate
end CVPRelease.TrialTable
