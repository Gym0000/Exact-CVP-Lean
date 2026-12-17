import ExactCVP.ReleaseCenterRAMPlaced

/-! # A conditional center in the actual level chart -/

namespace CVPRelease.CenterRAM

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives
open CenterBits
open CVPBase.Distance (clear)

open CVP.BinaryFiber CVPBase RationalChart
open IntegerReverse (Reachable before program tapeBits)
open ScalarBounds (ratBits tapeBound)

variable {d r m k J H Y p row vec : ℕ} {W : Window} {mem : Memory}
  {A : Spec.Basis m (15*d+r)} {M : Maps (15*d) r}
  {hk : k ≤ 15*d+r} {t : Fin m → ℚ} {y : Fin (15*d+r-k) → ℤ}
  {q : Fin k → ℚ} {i : Fin k} {v : Fin k → ℤ}

/-- The caller supplies the row at the selected level and the concatenation
of the reached state with the old suffix. -/
def LevelResident (mem : Memory) (row vec : ℕ) (A : Spec.Basis m (15*d+r))
    (M : Maps (15*d) r) (J : ℕ) (hk : k ≤ 15*d+r) (t : Fin m → ℚ)
    (y : Fin (15*d+r-k) → ℤ) (i : Fin k) (v : Fin k → ℤ) : Prop :=
  let C := levelMatrix A M J
  let l := i.castLE hk
  Resident mem row vec (gsCoordinate C l t) (laterRow l (gsCoeff C l))
    (ChartBasis.concat (15*d+r) v y)

/-- Positions of the resident inputs within a caller's window. -/
structure Layout (W : Window) (row vec n : ℕ) : Prop where
  high : 256 < row
  endRow : row + 2 + 2*n ≤ W.hi
  vector : 0 < n → 256 < vec ∧ vec+n ≤ W.hi

theorem level_width (n H Y p : ℕ) :
    width n H (Y + outputGrowth n H p) = Y + centerGrowth n H p := by
  rw [width, centerGrowth, Nat.add_assoc]

def levelTicks (n H Y p : ℕ) := ticks n H (Y + outputGrowth n H p)

theorem levelTicks_eq (n H Y p : ℕ) :
    levelTicks n H Y p = 25*n + 12*(Y + centerGrowth n H p) + 45 := by
  rw [levelTicks, ticks, level_width]
  unfold rawTicks
  omega

theorem reached_bounds (h : Fields (levelMatrix A M J) hk t q H)
    (hy : ∀ j, (y j).natAbs.size ≤ Y) (hp : 1 ≤ p)
    (hv : Reachable p q (levelCenter A M J hk t y) i v)
    (loc : Layout W row vec (15*d+r)) (wide : Y + centerGrowth (15*d+r) H p ≤ W.width) :
    let C := levelMatrix A M J
    let l := i.castLE hk
    Bounds W row vec (gsCoordinate C l t) (laterRow l (gsCoeff C l))
      (ChartBasis.concat (15*d+r) v y) H (Y + outputGrowth (15*d+r) H p) :=
  ⟨h.coordinate i, h.row i,
    concat_size (reachable_size h hy hp hv) (fun j => (hy j).trans (Nat.le_add_right _ _)),
    loc.high, loc.endRow, loc.vector, (level_width ..).trans_le wide⟩

/-- Return the canonical chart center at any reachable history.
The unreduced fraction is identified using the chart's denominator theorem. -/
theorem level_runs (h : Fields (levelMatrix A M J) hk t q H)
    (hy : ∀ j, (y j).natAbs.size ≤ Y) (hp : 1 ≤ p)
    (hv : Reachable p q (levelCenter A M J hk t y) i v)
    (loc : Layout W row vec (15*d+r)) (wide : Y + centerGrowth (15*d+r) H p ≤ W.width)
    (data : LevelResident mem row vec A M J hk t y i v) :
    Runs W text mem (levelTicks (15*d+r) H Y p) writes
      (Output (levelCenter A M J hk t y i v) (Y + centerGrowth (15*d+r) H p)) := by
  rw [(levelCenter_fraction A M J hk t y i v).1, ← level_width]
  exact runs_fraction (reached_bounds h hy hp hv loc wide) data

theorem level_placed {s : State} (h : Fields (levelMatrix A M J) hk t q H)
    (hy : ∀ j, (y j).natAbs.size ≤ Y) (hp : 1 ≤ p)
    (hv : Reachable p q (levelCenter A M J hk t y) i v)
    (loc : Layout W row vec (15*d+r)) (wide : Y + centerGrowth (15*d+r) H p ≤ W.width)
    (data : LevelResident s.mem row vec A M J hk t y i v) (live : s.halted = false) :
    ∃ z steps, ∀ P, At P s.pc (fragment ctl (lowered text) s.pc) → ∀ L, s.pc + 76 ≤ L →
      Execution W L P s z (15*d+r) H (Y + outputGrowth (15*d+r) H p)
        (levelCenter A M J hk t y i v) steps := by
  apply place_output (reached_bounds h hy hp hv loc wide).room _ live
  rw [level_width]
  exact level_runs h hy hp hv loc wide data

/-- A real chart using the actual squared widths automatically supplies
positivity. Both the rational and real center are determined by the two words. -/
theorem geometric_runs {Q : ℚ} (hA : LinearIndependent ℚ A.col) (cut : 15*d ≤ k)
    (hQ : 0 < Q) (ht : ∀ l, Spine.Fits H (gsCoordinate (levelMatrix A M J) l t))
    (hc : ∀ l j, Spine.Fits H (gsCoeff (levelMatrix A M J) l j))
    (hw : ∀ l, Spine.Fits H (levelWidthSq A M J hk Q l))
    (hy : ∀ j, (y j).natAbs.size ≤ Y) (hp : 1 ≤ p)
    (hv : Reachable p (levelWidthSq A M J hk Q) (levelCenter A M J hk t y) i v)
    (loc : Layout W row vec (15*d+r)) (wide : Y + centerGrowth (15*d+r) H p ≤ W.width)
    (data : LevelResident mem row vec A M J hk t y i v) :
    Runs W text mem (levelTicks (15*d+r) H Y p) writes (fun u =>
      Output (levelCenter A M J hk t y i v) (Y + centerGrowth (15*d+r) H p) u ∧
      (u 222 : ℝ) / (u 223 : ℝ) =
        GPVChart.prefixCenter (levelChart A M J hA hk cut) (euclideanEmbedding t)
          (suffix A hA hk y) i v) := by
  have fields := Fields.of_all hk ht hc (levelWidthSq_pos A M J hA hk hQ) hw
  apply (level_runs fields hy hp hv loc wide data).result
  intro u _ out
  refine ⟨out, ?_⟩
  rw [out.num, out.den, Int.cast_natCast, levelChart_prefixCenter, Rat.cast_def]

#print axioms levelTicks
#print axioms level_runs
#print axioms level_placed
#print axioms geometric_runs

end CVPRelease.CenterRAM

