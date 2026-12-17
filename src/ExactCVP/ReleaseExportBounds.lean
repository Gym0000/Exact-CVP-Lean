import ExactCVP.ReleaseExportCleanup

/-!
# Separating the journal comparison from the copy budget

The exact bound is unconditional. The logarithm of the journal count can
also be paid from the guest ABI's existing journal potential. In particular
that charge need not be multiplied by the number of words exported.
-/

namespace CVPRelease.Export

open Guest
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

variable {F out pc cap n : ℕ} {g : Memory} {xs : List ℕ} {P : Program} {s t : State}

/-- The requested scale without any journal-width term. -/
def copyScale (F pc cap n : ℕ) (g : Memory) : ℕ :=
  (1 + min cap n) * (1 + addressBits F + addressBits pc) + space g + 1

theorem countBits_le (cap n : ℕ) (z : ℤ) : countBits cap n z ≤ addressBits n := by
  unfold countBits
  split <;> omega

theorem budget_linear (F pc cap n : ℕ) (g : Memory) :
    budget F pc cap n g ≤ 224 * copyScale F pc cap n g + 2 * addressBits n := by
  have := countBits_le cap n (g 0)
  unfold budget copyScale scale
  omega

/-- Any count fitting the existing width allowance gives the pure copy bound. -/
theorem budget_of_width (h : countBits cap n (g 0) ≤ copyScale F pc cap n g) :
    budget F pc cap n g ≤ 226 * copyScale F pc cap n g := by
  unfold budget copyScale scale at *
  omega

theorem budget_of_count_le_base (h : n ≤ F) (pc cap : ℕ) (g : Memory) :
    budget F pc cap n g ≤ 226 * copyScale F pc cap n g := by
  apply budget_of_width
  have le : addressBits n ≤ addressBits F := Nat.size_le_size h
  have := countBits_le cap n (g 0)
  rw [copyScale, Nat.add_mul, Nat.one_mul]
  omega

theorem budget_short_circuit (bad : g 0 < 0 ∨ (cap : ℤ) < g 0) (F pc n : ℕ) :
    budget F pc cap n g ≤ 224 * copyScale F pc cap n g := by
  unfold budget copyScale scale countBits
  split <;> omega

/-- For a store journal with high physical destinations, the count bits
fit in half of the journal potential reserved by the simulation. -/
theorem twice_width_le_log (hf : 257 ≤ F) (xs : List ℕ) :
    2 * addressBits xs.length ≤ logBits F xs := by
  have width : addressBits xs.length ≤ xs.length :=
    Nat.size_le.mpr (Nat.lt_two_pow_self)
  suffices 2 * xs.length ≤ logBits F xs by omega
  clear width
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih =>
    have pos : 0 < addressBits (data F a) := Nat.size_pos.mpr (by unfold data; omega)
    simp only [logBits, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

theorem budget_amortized (hf : 257 ≤ F) (pc cap : ℕ) (xs : List ℕ) (g : Memory) :
    budget F pc cap xs.length g ≤ 224 * copyScale F pc cap xs.length g + logBits F xs :=
  (budget_linear ..).trans (Nat.add_le_add_left (twice_width_le_log hf xs) _)

/-- Pathwise bound after an invocation which already paid for its journal. -/
theorem Returned.amortized (r : Returned P F out pc cap g xs s t) {paid : ℕ}
    (credit : s.time + logBits F xs ≤ paid) :
    t.time ≤ paid + 224 * copyScale F pc cap xs.length g := by
  have hb := budget_amortized r.retained.base pc cap xs g
  have := r.time
  omega

/-- Copy and erasure together have a linear price in the two separate
budgets. The comparison is absorbed into the cleanup allowance. -/
theorem fullBudget_le (hf : 257 ≤ F) (pc cap : ℕ) (xs : List ℕ) (g : Memory) :
    fullBudget F pc cap g xs ≤ 224 * copyScale F pc cap xs.length g +
      201 * ((xs.length+1) * (1 + addressBits F + addressBits xs.length +
        addressBits (pc+20)) + logBits F xs) := by
  have := budget_amortized hf pc cap xs g
  unfold fullBudget Clear.budget
  omega

end CVPRelease.Export
