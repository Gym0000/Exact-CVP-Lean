import ExactCVP.ReleasePickRowPacked

/-! A nonzero cut and three equally weighted but different signed records.
The bidiagonal basis sends the last two coordinates to the projected
pair (u+v,v), of squared length five in all three cases. -/

namespace CVPRelease.PickRow

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber CVPBase RationalChart
open CenterBits
open ScalarBounds (tapeBound)
open IntegerReverse (tapeBits)

namespace Boundary

def records : List (Fin 2 → ℤ) :=
  [fun j => if j.val = 0 then -3 else 1,
   fun _ => 1, fun j => if j.val = 0 then 3 else -1]

def test (bitsAt : ℕ → Bool) : Leaf 0 3 3 1 :=
  ⟨testBasis,testKey,0,by decide,fun _ => Exact.zero,Exact.integer 1,1,records,
    Nat.zero_lt_succ _,fun j => bitsAt j.val⟩

def scores : Fin 3 → ℚ :=
  RationalReader.score (k := 1) testBasis (fun _ => Exact.zero) records.get

theorem score_eq (j : Fin 3) : scores j = 5 := by
  fin_cases j <;> decide

theorem valid (f : ℕ → Bool) : 0 < (test f).V :=
  show 0 < Exact.integer 1 by decide

theorem small (f : ℕ → Bool) : (test f).Small 2 := by
  change ∀ i : Fin 3, ∀ j : Fin 2, (records.get i j).natAbs.size ≤ 2
  intro i j
  fin_cases i <;> fin_cases j <;> decide

theorem build_eq (v : ℚ) (hv : 0 < v) (pos : 0 < 3) :
    IntegerTable.build scores pos v 6 = Suffix.store (fun _ : Fin 3 => 64) := by
  unfold IntegerTable.build
  apply congrArg Suffix.store
  funext i
  obtain ⟨j,hj⟩ := (Suffix.minimum_spec scores pos).2
  rw [hj, score_eq, score_eq, IntegerTable.numerator_min _ _ hv]
  rfl

/-- Identify the actual table without evaluating the large series recurrence. -/
theorem table_eq (f : ℕ → Bool) : (test f).tab = Suffix.store (fun _ : Fin 3 => 64) := by
  rw [Leaf.table_eq]
  dsimp only [test, Leaf.p]
  exact build_eq (Exact.integer 1) (by decide) (by decide)

def fixture (len : ℕ) (f : ℕ → Bool) (tab : Suffix.Table 3) : Batch 3 1 1 len :=
  ⟨records, Nat.zero_lt_succ _, tab, fun j => f j.val⟩

theorem batch_eq (f : ℕ → Bool) :
    (test f).batch = fixture (test f).last f (Suffix.store (fun _ => 64)) :=
  congrArg (fixture (test f).last f) (table_eq f)

theorem total_eq (f : ℕ → Bool) : Suffix.total (test f).tab = 192 := by
  rw [table_eq]
  change Suffix.total (Suffix.store (fun _ : Fin 3 => 64)) = 192
  decide

theorem first_eq (f : ℕ → Bool) : (test f).batch.first = 24 := by
  rw [Leaf.first_eq, total_eq]
  rfl

theorem chart (f : ℕ → Bool) : Chart (test f) 1 := by
  unfold Chart
  change Fields (levelMatrix testBasis testKey 0) (by decide : 1 ≤ 15*0+3)
    (fun _ => Exact.zero) (levelWidthSq testBasis testKey 0 (by decide) (Exact.integer 1)) 1
  constructor
  · intro i
    simp only [Exact.zero_eq, gsCoordinate, dotProduct, mul_zero, Finset.sum_const_zero, zero_div]
    rw [fits_iff]
    decide
  · intro i j _
    rw [fits_iff, gsCoeff, gsCoordinate, ← Exact.gs_eq, ← Exact.lengthSq_eq,
      ← Exact.dot_eq, ← Exact.div_eq]
    fin_cases i
    fin_cases j <;> decide
  · intro i
    fin_cases i
    decide
  · intro i
    rw [fits_iff]
    fin_cases i
    decide

end Boundary
end CVPRelease.PickRow
