import ExactCVP.ReleaseShiftBlockSingleton

/-! # Ties, reverse adjacency and zero-bit entries -/

namespace CVPRelease.ShiftBlock.Boundary

open CVP.Checks.AVW CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm
open RSA.RAM.Lib RSA.RAM.Lib.Compose

/-- A tiny row-major table with explicitly ordered entries. -/
def square (a b c d : ℤ) : HighBits.Edge 2 :=
  fun i j => if i.val = 0 then (if j.val = 0 then a else b)
    else (if j.val = 0 then c else d)

def ab := square 5 (-2) (-2) 1
def bc := square (-3) 4 0 (-3)
def ca := square 7 7 (-6) 2

theorem mixed_minima : edgeMin ab = -2 ∧ edgeMin bc = -3 ∧ edgeMin ca = -6 := by decide

theorem mixed_peak : highest (encode ab bc ca) = 104 := by decide

private theorem fits_ab : Edge.FitsTable 3 ab := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

private theorem fits_bc : Edge.FitsTable 3 bc := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

private theorem fits_ca : Edge.FitsTable 3 ca := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

/-- Two tied minima and a nonsymmetric CA square. The destination starts
at 257, the source immediately follows, and its last word is at hi-1. -/
theorem mixed_run {m : Memory} (r : Registers 269 257 2 m)
    (input : BlockABI.SignedAt m 269 ab bc ca) :
    Runs (window 269 257 3 2) text m (ticks 3 2) (writes 257 2) (fun u =>
      Result 269 257 3 ab bc ca u ∧
      BlockABI.SignedAt u 257 (square 56 0 4 28) (square 0 56 26 2) (square 104 104 1 65) ∧
      u 35 = 104 ∧ u 240 = 7 ∧ u 211 = 8 ∧ u 214 = 1024 ∧ u 249 = 40 ∧ u 218 = 240) := by
  have sep : apart 269 (3*(2*2)) 257 (3*(2*2)) := .inr le_rfl
  have path := resident_run (by decide : 0 < 2) (by decide : 256 < 269) (by decide : 256 < 257)
    (apart_disjoint sep) r.dim r.srcPtr r.basePtr input fits_ab fits_bc fits_ca
  apply path.result
  intro u _ out
  have hh : height (encode ab bc ca) = 7 := by rw [height,mixed_peak]; decide
  have counts := out.outputs
  rw [hh] at counts
  refine ⟨out,⟨?_,?_,?_⟩,?_,counts.height,counts.side,counts.denom,counts.mult,counts.reps⟩
  · intro i j
    rw [out.encoded.1 i j]
    fin_cases i <;> fin_cases j <;> decide
  · intro i j
    rw [out.encoded.2.1 i j]
    fin_cases i <;> fin_cases j <;> decide
  · intro i j
    rw [out.encoded.2.2 i j]
    fin_cases i <;> fin_cases j <;> decide
  · rw [out.peak,mixed_peak]
    rfl

def blank : HighBits.Edge 2 := fun _ _ => 0

/-- In the other order of adjacent intervals, all inputs are zero and
the only nonzero output bits come from the row digits. -/
theorem zero_width_run {m : Memory} (r : Registers 257 269 2 m)
    (input : BlockABI.SignedAt m 257 blank blank blank) :
    Runs (window 257 269 0 2) text m (ticks 0 2) (writes 269 2) (fun u =>
      Result 257 269 0 blank blank blank u ∧
      u 271 = 4 ∧ u 275 = 2 ∧ u 279 = 1 ∧
      u 35 = 4 ∧ u 240 = 3 ∧ u 211 = 4 ∧ u 214 = 64 ∧ u 249 = 26 ∧ u 218 = 224) := by
  have sep : apart 257 (3*(2*2)) 269 (3*(2*2)) := .inl le_rfl
  have fit : Edge.FitsTable 0 blank := fun _ _ => le_rfl
  have path := resident_run (by decide : 0 < 2) (by decide : 256 < 257) (by decide : 256 < 269)
    (apart_disjoint sep) r.dim r.srcPtr r.basePtr input fit fit fit
  apply path.result
  intro u _ out
  have high : highest (encode blank blank blank) = 4 := by decide
  have hh : height (encode blank blank blank) = 3 := by rw [height,high]; decide
  have counts := out.outputs
  rw [hh] at counts
  refine ⟨out,(out.encoded.1 1 0).trans (by decide),
    (out.encoded.2.1 1 0).trans (by decide),(out.encoded.2.2 1 0).trans (by decide),
    ?_,counts.height,counts.side,counts.denom,counts.mult,counts.reps⟩
  rw [out.peak,high]
  rfl

#print axioms mixed_run
#print axioms zero_width_run

end CVPRelease.ShiftBlock.Boundary
