import ExactCVP.ReleaseWarmClearPacked

/-! # Empty dimensions and the physical layout of a signed rectangle -/

namespace CVPRelease.WarmClear

open LinftySVP.Algorithm (Memory bits addressBits State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun RowAt TableAt)
open Spec (Basis fractions rows)
open ActualTags (queries bitLift)

namespace Boundary

open WarmTargets (packed)
open GramScale (columns rhs)
variable {s : Memory} {m n b p : ℕ}

/-- Even with no matrix rows all n tape cells are decoded. The two empty
products are saved at distinct addresses immediately after the row. -/
theorem no_rows {B : Basis 0 n} {t : Fin 0 → ℚ} {w : Fin n → Bool}
    (low : 257 < p) (h : WarmTargets.Result (packed p 0 n) b B t w s) :
    let f := WarmTargets.limit p 0 n
    Runs (window f 0 n b) packedText s (13*n+149) (packedWrites f 0 n)
      (fun u => RowAt u f (bitLift w) ∧ u (f+n) = 1 ∧ u (f+n+1) = 1 ∧
        u 213 = ((f+n+2 : ℕ) : ℤ) ∧ u (f+n+2) = s (f+n+2)) := by
  intro f
  have args : ∀ i j, WarmTargets.Fits b (B i j) := fun i => Fin.elim0 i
  have time : 13*n+149 = 4+ticks 0 n := by rw [ticks_eq, Nat.zero_mul]; omega
  rw [time]
  apply (packed_runs low h args).result
  intro u fr out
  have left := out.left.scale
  have right := out.right.scale
  have top : limit f 0 n = f+n+2 := by rw [limit_eq, Nat.zero_mul]
  have next := out.next
  change u 213 = (limit f 0 n : ℤ) at next
  rw [top] at next
  have keep : u (f+n+2) = s (f+n+2) := by
    have high : 257 < f := by unfold f WarmTargets.limit; omega
    apply fr
    rw [packedWrites, Finset.mem_insert, footprint, mem_writes, mem_bank, top]
    omega
  simp only [rightBase, leftBase, afterSide, scaleAt, gramBase, scoreBase, Nat.zero_mul,
    Nat.mul_zero, Nat.add_zero, Twice.inputDen_eq, CVPBase.Distance.denominator,
    Finset.univ_eq_empty, Finset.prod_empty, Nat.cast_one] at left right
  exact ⟨out.shift, left, right, next, keep⟩

/-- With n = 0 the first target is t, the second is the zero vector.
The two Gram slices each contain just the corresponding target. -/
theorem no_columns {B : Basis m 0} {t : Fin m → ℚ} {w : Fin 0 → Bool}
    (low : 257 < p) (h : WarmTargets.Result (packed p m 0) b B t w s) :
    let f := WarmTargets.limit p m 0
    let l := leftBase f 0
    let r := rightBase f m 0
    Runs (window f m 0 b) packedText s (122*m+149) (packedWrites f m 0)
      (fun u => Cleared l B t u ∧ Cleared r B 0 u ∧
        RowAt u (gramBase l m 0) (rhs B t) ∧ RowAt u (gramBase r m 0) (rhs B 0) ∧
        u (scaleAt r m 0) = 1) := by
  intro f l r
  have args : ∀ i j, WarmTargets.Fits b (B i j) := fun _ j => Fin.elim0 j
  have time : 122*m+149 = 4+ticks m 0 := by rw [ticks_eq, Nat.mul_zero, Nat.zero_add]; omega
  have eq : queries B t w = (t, 0) := by
    apply Prod.ext
    · funext i
      rw [(WarmTargets.queries_row B t w i).1, WarmTargets.selected_zero]
      simp
    · funext i
      rw [(WarmTargets.queries_row B t w i).2, WarmTargets.selected_zero]
      simp
  rw [time]
  apply (packed_runs low h args).result
  intro u _ out
  have left := out.left
  have right := out.right
  rw [eq] at left right
  refine ⟨left, right, by simpa using left.packed.target,
    by simpa using right.packed.target, ?_⟩
  change u (scaleAt (rightBase (WarmTargets.limit p m 0) m 0) m 0) = 1
  rw [right.scale, Twice.inputDen_eq]
  simp [CVPBase.Distance.denominator]

/-- Two rows, three columns, a skipped negative entry, and exact cancellation. -/
def matrix : Basis 2 3 := Matrix.of ![![1/2, -1/3, 0], ![2, 3/5, -1/2]]
def target : Fin 2 → ℚ := ![1/4, 5/12]
def tags : Fin 3 → Bool := ![true, false, true]
def first : Fin 2 → ℚ := ![0, -1/3]
def second : Fin 2 → ℚ := ![-1/4, -3/4]
def source : List ℤ := [1,2,-1,3,0,1,2,1,3,5,-1,2,1,4,5,12]

theorem example_queries : queries matrix target tags = (first, second) := by
  rw [ActualTags.queries_eq]
  apply Prod.ext <;> funext i <;> fin_cases i <;>
    norm_num [Twice.shifted, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, matrix,
      target, bitLift, tags, first, second]

theorem example_fields : WarmTargets.Widths 4 matrix target := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [WarmTargets.Fits, matrix] <;> decide
  · intro i
    fin_cases i <;> norm_num [WarmTargets.Fits, target] <;> decide

theorem example_inputs (data : WordsAt s 258 source) (tape : WordsAt s 274 [2,1,2]) :
    WarmTargets.Inputs s (packed 258 2 3) matrix target tags := by
  apply WarmTargets.packed_fields
  · rw [show fractions (rows matrix) ++ fractions (List.ofFn target) = source by decide +kernel]
    exact data
  · intro i
    fin_cases i
    · exact tape 0
    · exact tape 1
    · exact tape 2

def gramWords {m n : ℕ} (B : Basis m n) (t : Fin m → ℚ) : List ℤ :=
  List.ofFn (fun k : Fin (n*m) => columns B t k.divNat k.modNat) ++ List.ofFn (rhs B t)

theorem gram_words {B : Basis m n} {t : Fin m → ℚ}
    (data : GramRAM.Packed s p (columns B t) (rhs B t)) : WordsAt s p (gramWords B t) := by
  apply OutStream.words_append (Edge.rowAt_iff_words.mp (Edge.tableAt_iff_flat.mp data.col))
  rw [List.length_ofFn]
  exact Edge.rowAt_iff_words.mp data.target

structure Expected (s : Memory) : Prop where
  input : WordsAt s 258 source
  tape : WordsAt s 274 [2,1,2]
  normalized : WordsAt s 277 [0,1,-1,3,-1,4,-3,4]
  h : WordsAt s 290 [1,0,1]
  rawL : WordsAt s 293 [1,2,-1,3,0,1,2,1,3,5,-1,2,0,1,-1,3]
  scoresL : WordsAt s 309 [90,-60,0,360,108,-90,0,-60]
  gramL : WordsAt s 317 [90,360,-60,108,0,-90,0,-60]
  denL : s 325 = 180
  rawR : WordsAt s 326 [1,2,-1,3,0,1,2,1,3,5,-1,2,-1,4,-3,4]
  scoresR : WordsAt s 342 [480,-320,0,1920,576,-480,-240,-720]
  gramR : WordsAt s 350 [480,1920,-320,576,0,-480,-240,-720]
  denR : s 358 = 960
  endPtr : s 213 = 359

theorem example_left (h : Cleared 293 matrix first s) :
    WordsAt s 293 [1,2,-1,3,0,1,2,1,3,5,-1,2,0,1,-1,3] ∧
    WordsAt s 309 [90,-60,0,360,108,-90,0,-60] ∧
    WordsAt s 317 [90,360,-60,108,0,-90,0,-60] ∧ s 325 = 180 := by
  have raw := h.fields
  have score := h.twice (Twice.Placement.left first)
  have gram := gram_words h.packed
  rw [show (CVPRelease.Input.fields matrix first).drop 2 =
    [1,2,-1,3,0,1,2,1,3,5,-1,2,0,1,-1,3] by decide +kernel] at raw
  rw [show DenomRAM.packed (Twice.prepare matrix first first 0) =
    [90,-60,0,360,108,-90,0,-60] by decide +kernel] at score
  rw [show gramWords matrix first = [90,360,-60,108,0,-90,0,-60] by decide +kernel] at gram
  exact ⟨raw, score, gram, h.scale.trans (by decide +kernel)⟩

theorem example_right (h : Cleared 326 matrix second s) :
    WordsAt s 326 [1,2,-1,3,0,1,2,1,3,5,-1,2,-1,4,-3,4] ∧
    WordsAt s 342 [480,-320,0,1920,576,-480,-240,-720] ∧
    WordsAt s 350 [480,1920,-320,576,0,-480,-240,-720] ∧ s 358 = 960 := by
  have raw := h.fields
  have score := h.twice (Twice.Placement.right second)
  have gram := gram_words h.packed
  rw [show (CVPRelease.Input.fields matrix second).drop 2 =
    [1,2,-1,3,0,1,2,1,3,5,-1,2,-1,4,-3,4] by decide +kernel] at raw
  rw [show DenomRAM.packed (Twice.prepare matrix second 0 second) =
    [480,-320,0,1920,576,-480,-240,-720] by decide +kernel] at score
  rw [show gramWords matrix second = [480,1920,-320,576,0,-480,-240,-720]
    by decide +kernel] at gram
  exact ⟨raw, score, gram, h.scale.trans (by decide +kernel)⟩

#print axioms no_rows
#print axioms no_columns
#print axioms example_left
#print axioms example_right

end Boundary
end CVPRelease.WarmClear
