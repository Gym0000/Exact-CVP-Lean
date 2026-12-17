import ExactCVP.ReleaseLevelFields
import ExactCVP.ReleaseSetup
import ExactCVP.ReleaseReverseRAM
import RSA.RAM.Lib.Scalar.Normalize

/-! # Integer input and the exact maximum of the reduced prefix widths -/

namespace CVPRelease.VarianceRAM

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open ScalarBounds (ratBits tapeBound)

open CVP.BinaryFiber RationalChart LevelReuse

/-- Three length-k diagonals, the shared cache denominator and the input variance. -/
structure Data (k : ℕ) where
  D : ℤ
  d : Fin k → ℤ
  e : Fin k → ℤ
  delta : Fin k → ℤ
  Q : ℚ

variable {k : ℕ}

/-- Characterization including the empty domain. -/
theorem maximum_le {f : Fin k → ℕ} {b : ℕ} :
    RationalReader.maximum f ≤ b ↔ ∀ i, f i ≤ b := by
  constructor
  · exact fun h i => (RationalReader.le_maximum f i).trans h
  · intro h
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      rw [RationalReader.maximum]
      exact max_le (h _) (ih fun i => h i.succ)

namespace Data
variable (x : Data k)

def num (i : Fin k) := x.Q.num * x.d i * x.D * x.D
def den (i : Fin k) := (x.Q.den : ℤ) * x.delta i * x.delta i * x.e i
def q (i : Fin k) := LevelReuse.div (x.num i) (x.den i)

theorem q_eq (i : Fin k) : x.q i = (x.num i : ℚ) / (x.den i : ℚ) :=
  LevelReuse.div_eq _ _

/-- Bit meter of the unprocessed fields, independent of the resulting fractions. -/
def fieldBits := max (max (ratBits x.Q) (ScalarBounds.bits x.D.natAbs))
  (RationalReader.maximum fun i =>
    max (max (ScalarBounds.bits (x.d i).natAbs) (ScalarBounds.bits (x.e i).natAbs))
      (ScalarBounds.bits (x.delta i).natAbs))

theorem fits {H : ℕ} : x.fieldBits ≤ H ↔
    (bits x.Q.num ≤ H ∧ bits (x.Q.den : ℤ) ≤ H) ∧ bits x.D ≤ H ∧
    ∀ i, bits (x.d i) ≤ H ∧ bits (x.e i) ≤ H ∧ bits (x.delta i) ≤ H := by
  simp only [fieldBits, max_le_iff, maximum_le, ScalarBounds.ratBits_le,
    ScalarBounds.bits_eq_size, and_assoc]
  rfl

/-- At the loop guard exactly the indices below j have been processed. -/
def peak (j : ℕ) := RationalReader.maximum fun i : Fin k =>
  if i.val < j then ratBits (x.q i) else 0

theorem peak_le {j b : ℕ} : x.peak j ≤ b ↔ ∀ i : Fin k, i.val < j → ratBits (x.q i) ≤ b := by
  rw [peak, maximum_le]
  constructor
  · intro h i hi
    simpa only [ite_eq_left hi] using h i
  · intro h i
    split
    · exact h i ‹_›
    · exact Nat.zero_le _

theorem peak_zero : x.peak 0 = 0 :=
  Nat.eq_zero_of_le_zero ((x.peak_le).mpr fun i hi => (Nat.not_lt_zero i.val hi).elim)

theorem peak_step (i : Fin k) :
    x.peak (i.val+1) = max (x.peak i.val) (ratBits (x.q i)) := by
  apply le_antisymm
  · apply x.peak_le.mpr
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | eq
    · exact (x.peak_le.mp le_rfl j lt).trans (le_max_left ..)
    · rw [Fin.ext eq]
      exact le_max_right ..
  · have h := x.peak_le.mp (le_refl (x.peak (i.val+1)))
    exact max_le (x.peak_le.mpr fun j hj => h j (by omega)) (h i (by omega))

theorem peak_full : x.peak k = RationalReader.maximum (fun i => ratBits (x.q i)) := by
  simp [peak]

end Data

variable {m d r : ℕ} (C : Cache (15*d+r)) (M : Maps (15*d) r) (J : ℕ)
  (hk : k ≤ 15*d+r) (Q : ℚ)

/-- Restrict the original cache to the required prefix without reordering it. -/
def fields : Data k where
  D := C.denominator
  d i := C.before (i.castLE hk)
  e i := C.entries (i.castLE hk) (i.castLE hk)
  delta i := Shear.T M J (i.castLE hk) (i.castLE hk)
  Q := Q

theorem fields_q : (fields C M J hk Q).q = widths C M J hk Q := by
  funext i
  rw [Data.q_eq, widths, variance, Exact.div_eq, square]
  dsimp only [Data.num, Data.den, fields]
  rw [LevelReuse.div_eq, div_div_eq_mul_div]
  simp only [Int.cast_mul, Int.cast_natCast]
  have eq : (Q.num : ℚ) = Q * Q.den := by
    exact (div_eq_iff (by exact_mod_cast Q.den_ne_zero : (Q.den : ℚ) ≠ 0)).mp (Rat.num_div_den Q)
  rw [eq]
  rw [show Q * (Q.den : ℚ) * _ * _ * _ =
      (Q * ((C.before (i.castLE hk) : ℚ) * (C.denominator * (C.denominator : ℚ)))) * Q.den by ring,
    show (Q.den : ℚ) * _ * _ * _ =
      ((Shear.T M J (i.castLE hk) (i.castLE hk) : ℚ) *
      Shear.T M J (i.castLE hk) (i.castLE hk) * C.entries (i.castLE hk) (i.castLE hk)) * Q.den by ring]
  exact mul_div_mul_right _ _ (by exact_mod_cast Q.den_ne_zero)

variable {B : Spec.Basis m (15*d+r)} (t : Fin m → ℚ)

theorem prepared_q (full : LinearIndependent ℚ B.col) :
    (fields (prepare B t) M J hk Q).q = levelWidthSq B M J hk Q :=
  (fields_q ..).trans (widths_eq M J t full hk Q)

/-- The reverse inequality uses the identical diagonal of the blank shear.
The forward inequality is the reader's bound for the actual shear. -/
theorem prepared_peak (full : LinearIndependent ℚ B.col) :
    (fields (prepare B t) M J hk Q).peak k = RationalReader.width B hk J Q := by
  rw [Data.peak_full, prepared_q M J hk Q t full]
  apply le_antisymm
  · exact maximum_le.mpr (RationalReader.enough B hk M J Q)
  · apply maximum_le.mpr
    intro i
    have eq : levelWidthSq B (RationalReader.blanks d r) J hk Q i =
        levelWidthSq B M J hk Q i := by
      rw [levelWidthSq_eq, levelWidthSq_eq, Shear.T_diag, Shear.T_diag]
    rw [eq]
    exact RationalReader.le_maximum (fun j => ratBits (levelWidthSq B M J hk Q j)) i

#print axioms Data.q
#print axioms Data.fieldBits
#print axioms Data.peak
#print axioms fields
#print axioms prepared_peak

end CVPRelease.VarianceRAM
