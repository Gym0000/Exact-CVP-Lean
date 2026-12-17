import ExactCVP.ReleaseAdjCheckBoundary
import ExactCVP.ReleaseAdjCheckDecision

/-!
# Signed rectangular examples with common denominator three

The second column has a large negative component along the first.
The last coordinate of the third column toggles between a strict
violation and equality without changing the earlier tests.
-/

namespace CVPRelease.AdjCheck

open GramCore (Data Column)
open GramRebase (Represents cache)
open LinftySVP.Algorithm (Memory)
open RSA.RAM.Lib.Compose
open Spec (Basis)

def sampleX (b : ℤ) : Data 4 3 := fun j i =>
  match j.val, i.val with
  | 0, 0 => 1
  | 1, 0 => -7
  | 1, 1 => 2
  | 2, 2 => 1
  | 2, 3 => b
  | _, _ => 0

def sampleY : Column 4 := fun i => -((i.val : ℤ)+1)

def sampleCache (b : ℤ) := cache 3 (sampleX b) sampleY

def sampleBasis (b : ℤ) : Basis 4 3 := fun i j => (3 : ℚ)⁻¹ * (sampleX b j i : ℚ)

def sampleTarget : Fin 4 → ℚ := fun i => (3 : ℚ)⁻¹ * (sampleY i : ℚ)

theorem sample_rep (b : ℤ) : Represents (sampleX b) sampleY 3 (sampleBasis b) sampleTarget := by
  refine ⟨by decide,fun j => ?_,?_⟩
  · rw [GramCore.basis_col, GramCore.cast_eq]
    funext i
    simp [Matrix.col_apply, sampleBasis]
  · rw [GramCore.cast_eq]
    funext i
    simp [sampleTarget]

theorem sample_full (b : ℤ) : LinearIndependent ℚ (sampleBasis b).col := by
  rw [Fintype.linearIndependent_iff]
  intro g h j
  have first := congrFun h 0
  have second := congrFun h 1
  have third := congrFun h 2
  norm_num [Fin.sum_univ_succ, Matrix.col_apply, sampleBasis, sampleX] at first second third
  fin_cases j <;> simp <;> linarith

theorem comparison_values :
    let F := sampleCache 0
    let E := sampleCache 1
    F.entries 0 1 = -7 ∧ F.target 0 = -1 ∧
    gap F 0 = 0 ∧ gap F 1 = -7 ∧ gap F 2 = 8 ∧
    scan F 2 = true ∧ scan F 3 = false ∧
    gap E 1 = -7 ∧ gap E 2 = 0 ∧ scan E 3 = true := by decide

/-- The initial flag could already be one. Only the final pair fails.
The machine overwrites the flag, returns index two and prevents enumeration. -/
theorem last_bad_runs (dirty : Memory) (U : Tiny.Change 3) :
    let F := sampleCache 0
    let q := Tiny.Request.mk (sampleBasis 0) sampleTarget U
    ∃ s, Input 258 F s ∧ s 220 = dirty 220 ∧ s 256 = dirty 256 ∧
      Runs (window 258 3 (cacheBits F)) text s 63 writes (fun u =>
        u 220 = 0 ∧ u 30 = 2 ∧ u 240 = dirty 240 ∧ u 257 = dirty 257 ∧
        u 277 = dirty 277 ∧ MixedRadix.evaluate q = none ∧ q.eval = none) := by
  intro F q
  obtain ⟨s,h,keep⟩ := dirty_input (C := F) dirty (by decide : 257 ≤ 258) (by decide)
  refine ⟨s,h,keep 220 (by decide) (by decide) (by decide),
    keep 256 (by decide) (by decide) (by decide), ?_⟩
  have path := last_pair (n := 1) (by decide : 257 ≤ 258) h (by decide)
  have check := scan_checked (sample_rep 0) (sample_full 0)
  have bad : Tiny.checked (Tiny.table (sampleBasis 0)) ≠ true := by
    rw [← check]
    decide
  have no : MixedRadix.evaluate q = none := by
    rw [MixedRadix.evaluate]
    exact ite_eq_right bad
  apply path.result
  intro u fr out
  obtain ⟨zero, idx⟩ := out.2 (by decide)
  refine ⟨zero,idx, (fr 240 (by decide)).trans (keep 240 (by decide) (by decide) (by decide)),
    (fr 257 (by decide)).trans (keep 257 (by decide) (by decide) (by decide)),
    (fr 277 (by decide)).trans (keep 277 (by decide) (by decide) (by decide)),
    no, (MixedRadix.evaluate_eq q).symm.trans no⟩

/-- Equality at the last pair accepts even from an old zero flag. -/
theorem equality_runs (dirty : Memory) (U : Tiny.Change 3) :
    let E := sampleCache 1
    let q := Tiny.Request.mk (sampleBasis 1) sampleTarget U
    ∃ s, Input 258 E s ∧ s 220 = dirty 220 ∧
      Runs (window 258 3 (cacheBits E)) text s 63 writes (fun u =>
        u 220 = 1 ∧ MixedRadix.evaluate q = some (MixedRadix.solve q.basis q.target U) ∧
        q.eval = some (MixedRadix.solve q.basis q.target U)) := by
  intro E q
  obtain ⟨s,h,keep⟩ := dirty_input (C := E) dirty (by decide : 257 ≤ 258) (by decide)
  refine ⟨s,h,keep 220 (by decide) (by decide) (by decide), ?_⟩
  have path := (runs (sample_rep 1) (sample_full 1) (by decide : 257 ≤ 258) h).1
  apply path.result
  intro u _ out
  have flag := out.flag
  rw [← scan_checked (sample_rep 1) (sample_full 1)] at flag
  have one : u 220 = 1 := flag.trans (by decide)
  have d := out.decision sampleTarget U
  exact ⟨one,d.agrees.trans (d.accept.mp one),d.accept.mp one⟩

/-- Reordering the orthogonal lengths gives 4, 1, 1 before division by
the common square. A later pass must preserve the earlier failure. -/
def earlyCache :=
  let X : Data 4 3 := fun j i =>
    match j.val, i.val with
    | 0, 0 => 2
    | 1, 1 | 2, 2 => 1
    | _, _ => 0
  cache 3 X sampleY

theorem early_bad_runs (dirty : Memory) :
    gap earlyCache 1 = 8 ∧ gap earlyCache 2 = -16 ∧
    ∃ s, Input 258 earlyCache s ∧ s 220 = dirty 220 ∧
      Runs (window 258 3 (cacheBits earlyCache)) text s 63 writes
        (fun u => u 220 = 0 ∧ u 30 = 1 ∧ u 256 = 1) := by
  obtain ⟨s,h,keep⟩ := dirty_input (C := earlyCache) dirty (by decide : 257 ≤ 258) (by decide)
  refine ⟨by decide,by decide,s,h,keep 220 (by decide) (by decide) (by decide),?_⟩
  obtain ⟨u,path,_,v,ctrl⟩ := scan_exact (layout (by decide : 257 ≤ 258) 3 _) (cache_fits _) h
  obtain ⟨i,_,idx,bad,_⟩ := v.witness (by decide)
  have eq : i = 1 := by fin_cases i <;> first | rfl | exact absurd bad (by decide)
  exact path.runs ⟨v.flag.trans (by decide),by rw [idx,eq]; rfl,ctrl⟩

#print axioms sampleCache
#print axioms sample_rep
#print axioms sample_full
#print axioms comparison_values
#print axioms last_bad_runs
#print axioms equality_runs
#print axioms early_bad_runs
end CVPRelease.AdjCheck
