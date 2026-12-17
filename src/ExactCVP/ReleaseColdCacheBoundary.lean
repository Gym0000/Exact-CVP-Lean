import ExactCVP.ReleaseColdCacheRead

/-! # Empty slices, arbitrary saved words and an actual change of scale -/
namespace CVPRelease.ColdCache

open LinftySVP.Algorithm (bits addressBits Memory State Program run WellFormed)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Spec (Basis cvpBits)
open GramScale (columns rhs)
open Edge (ExactRun RowAt TableAt)

namespace Boundary

variable {f p q m : ℕ} {s : Memory}

/-- Zero rank still copies the target and writes the canonical denominator.
This works with a nonempty, arbitrarily wide signed target. -/
theorem zero_rank {B : Basis m 0} {t : Fin m → ℚ} (h : Input p q f B t s) :
    let w := width B t s
    Runs (window f m 0 w) text s (21*m+85) (writes f m 0) (fun v =>
      RowAt v f (rhs B t) ∧ RowAt v (f+m) (rhs B t) ∧
      v (f+m+m) = (Twice.inputDen B t : ℤ) ∧ v 38 = 1 ∧
      v 226 = (f : ℤ) ∧ v 227 = ((f+m+m : ℕ) : ℤ) ∧
      v 212 = ((f+m+m+1 : ℕ) : ℤ) ∧ Guest.Clean (f+m+m+1) v) := by
  intro w
  have eq : ticks m 0 = 21*m+85 := by
    have k := twice_ticks m 0
    simp only [Nat.zero_mul, Nat.mul_zero, Nat.zero_add] at k
    omega
  rw [← eq]
  apply (runs h linearIndependent_empty_type).1.result
  intro v _ out
  have col := out.packed.target
  have gram := out.gram.target
  have den := out.canonical
  have base := out.cachePtr
  have cur := out.cursor
  have clean := out.clean
  simp only [chart, finish, residual, RawCache.base, RawCache.dest, CacheRAM.cells,
    CacheRAM.denominator, CacheRAM.predecessors, CacheRAM.diagonals, CacheRAM.targets,
    Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero, Nat.one_mul] at col gram den base cur clean
  exact ⟨col, gram, den, out.last.trans out.cut, out.cols, base, cur, clean⟩

/-- All empty bases may coincide, including at the first permitted word.
Even the one-word cache contains a real product. -/
theorem empty (rank : s 240 = 0) (rows : s 241 = 0) (d : s 220 = 1)
    (mat : s 221 = 265) (vec : s 222 = 265) (cur : s 212 = 265)
    (tail : Guest.Clean 265 s) :
    let B : Basis 0 0 := 0
    let t : Fin 0 → ℚ := 0
    Runs (window 265 0 0 (width B t s)) text s 85 (writes 265 0 0)
      (fun v => v 265 = 1 ∧ v 226 = 265 ∧ v 227 = 265 ∧ v 212 = 266 ∧
        v 224 = s 224 ∧ v 231 = s 231 ∧ v 257 = s 257 ∧ Guest.Clean 266 v) := by
  intro B t
  have den : Twice.inputDen B t = 1 := by simp [Twice.inputDen]
  have h : Input 265 265 265 B t s := ⟨rank, rows, by rw [den]; exact d, mat, vec, cur,
    le_rfl, le_rfl, by decide, by decide, fun i => Fin.elim0 i, fun i => Fin.elim0 i, tail⟩
  apply (runs h linearIndependent_empty_type).1.result
  intro v _ out
  exact ⟨out.canonical.trans (by rw [den]; rfl), out.cols, out.cachePtr, out.cursor,
    out.moves, out.height, out.high 257 le_rfl (by decide), out.clean⟩

/-- Subtract the first column from the second. This cancels one
denominator two and changes the canonical product from 12 to 6. -/
def original : Basis 3 2 :=
  Matrix.of ![![mkRat 1 2, mkRat (-1) 2], ![mkRat 1 1, mkRat 2 1], ![mkRat 0 1, mkRat 1 1]]
def shear : Tiny.Change 2 := Matrix.of ![![1, -1], ![0, 1]]
def current : Basis 3 2 :=
  Matrix.of ![![mkRat 1 2, mkRat (-1) 1], ![mkRat 1 1, mkRat 1 1], ![mkRat 0 1, mkRat 1 1]]
def target : Fin 3 → ℚ := ![mkRat (-1) 3, mkRat 2 1, mkRat (-1) 1]
def oldColumns := GramRebase.multiply (columns original target) shear
def oldCache := GramRebase.cache (Twice.inputDen original target) oldColumns (rhs original target)

theorem changed :
    original * shear.map (Int.castRingHom ℚ) = current ∧
    Twice.inputDen original target = 12 ∧ Twice.inputDen current target = 6 ∧
    GramRebase.Represents oldColumns (rhs original target) 12 current target := by
  have eq : original * shear.map (Int.castRingHom ℚ) = current := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  have den : Twice.inputDen original target = 12 := by decide +kernel
  have rep := (GramRebase.original original target).right shear
  rw [eq, den] at rep
  exact ⟨eq, den, by decide +kernel, rep⟩

theorem independent : LinearIndependent ℚ current.col := by
  rw [CVPBase.linearIndependent_iff_gsLengthSq_pos]
  intro j
  rw [← RationalChart.Exact.lengthSq_eq]
  fin_cases j <;> decide +kernel

theorem old_incompatible (old : CacheRAM.Materialized 265 oldCache s) :
    ¬ CacheRAM.Materialized 265 (LevelReuse.prepare current target) s := by
  intro wrong
  have left : s 275 = 12 := old.den.trans (by decide +kernel)
  have right : s 275 = 6 := wrong.den.trans (by decide +kernel)
  omega

theorem expected_columns :
    WarmClear.Boundary.gramWords current target = [3,6,0,-6,6,6,-2,12,-6] := by
  decide +kernel

theorem expected_chart :
    CacheRAM.words (LevelReuse.prepare current target) = [45,18,0,4536,66,972,45,4536,1,45,6] := by
  decide +kernel

#print axioms zero_rank
#print axioms empty
#print axioms changed
#print axioms independent
#print axioms old_incompatible
#print axioms expected_columns
#print axioms expected_chart
end Boundary
end CVPRelease.ColdCache
