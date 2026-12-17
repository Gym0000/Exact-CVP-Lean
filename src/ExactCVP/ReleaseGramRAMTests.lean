import ExactCVP.ReleaseGramRAMBoundary
import ExactCVP.ReleaseGramRAMFull

/-! # Further machine boundary tests -/

namespace CVPRelease.GramRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open GramCore (Column dot blend project)
open Edge (ExactRun Fits RowAt)
open LinftySVP.Algorithm renaming bits → ramBits, addressBits → addrBits, Memory → Mem,
  Program → Prog, State → RamState, run → ramRun
open GramCore (Data)
open Edge (TableAt FitsTable)
open GramCore (Table step)

variable {W : Window} {s u : Mem} {p q m n w k : ℕ} {A : Data m n} {t : Column m}
  {T : Table m n}

/-- Signed dot, zero scale and a strictly negative nonintegral quotient.
The word read at r can have either sign. -/
theorem zero_scale_runs {r : ℕ} (a : ℤ) (ha : ramBits a ≤ 3) (lay : Layout W p q r 1)
    (input : Input p q r 5 0 ![-2] ![3] ![a] s) (width : 9 ≤ W.width) :
    Runs W projectText s 34 (projectWrites r 1)
      (fun u => u 220 = -6 ∧ u r = -3 ∧ Kept s u) := by
  have hv : Fits 3 (![-2] : Column 1) := by intro i; fin_cases i; decide
  have hx : Fits 3 (![3] : Column 1) := by intro i; fin_cases i; decide
  have hy : Fits 3 (![a] : Column 1) := by intro i; fin_cases i; exact ha
  apply (project_runs lay input (by decide) (by decide) (by decide) hv hx hy width).result
  intro u _ h
  refine ⟨h.value.trans (by decide), (h.output.ys 0).trans ?_, h.kept⟩
  change ((0 : ℤ)*a-(-6)*(-2))/5 = -3
  rw [zero_mul]
  decide

/-- Coincident pivot and original buffers in the writing version.
A zero residual is stored at every coordinate. -/
theorem self_project_runs {r : ℕ} (v : Column m) (d : ℤ)
    (lay : Layout W p p r m) (input : Input p p r d (dot v v) v v v s)
    (hd : ramBits d ≤ w) (hv : Fits w v) (width : 3*w ≤ W.width) :
    Runs W projectText s (projectTicks m) (projectWrites r m)
      (fun u => u 220 = dot v v ∧ RowAt u r (fun _ : Fin m => 0) ∧ RowAt u p v) := by
  apply (project_runs_wide lay input hd (dot_bits hv hv) hv hv hv width).result
  intro u _ h
  refine ⟨h.value, ?_, h.output.vs⟩
  intro i
  rw [h.output.ys i]
  simp [GramCore.project, blend]

/-- At zero rank the only column is the target, copied unchanged. -/
theorem no_pivots {t : Column m} {A : Data m 0} (lay : GramLayout W p q m 0)
    (input : FullInput p q A t s) (hx : Small w A t) (width : w ≤ (W.env 0).width) :
    Runs W fullText s (8*m+9) (fullWrites p m 0) (fun u => u 214 = 1 ∧ RowAt u p t) := by
  obtain ⟨u, path, result⟩ := full_of_cuts lay input hx width (fun i => Fin.elim0 i)
  rw [show 8*m+9 = fullTicks m 0 by simp [fullTicks, gramTicks, copyTicks]; omega]
  refine path.runs ⟨result.final.denom, ?_⟩
  simpa [GramCore.run] using result.final.ys.target

def exampleA : Data 2 2 := ![![1,-1], ![1,2]]
def exampleTarget : Column 2 := ![2,-3]
def exampleWindow : Window := ⟨258,270,27,by decide⟩

noncomputable def exampleMem (s : Mem) : Mem :=
  let a := ((s.update 210 2).update 211 264).update 212 258
  let b := ((a.update 216 2).update 258 1).update 259 (-1)
  let c := (b.update 260 1).update 261 2
  (c.update 262 2).update 263 (-3)

theorem example_layout : GramLayout exampleWindow 264 258 2 2 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  apply Finset.disjoint_left.mpr
  intro a ha hb
  rw [mem_rg] at ha hb
  omega

theorem example_input (s : Mem) : FullInput 264 258 exampleA exampleTarget (exampleMem s) := by
  refine ⟨?_, ?_, ?_, ?_, packed_iff.mpr ⟨?_, ?_⟩⟩
  · simp [exampleMem, Finsupp.update_apply]
  · simp [exampleMem, Finsupp.update_apply]
  · simp [exampleMem, Finsupp.update_apply]
  · simp [exampleMem, Finsupp.update_apply]
  · intro j i
    fin_cases j <;> fin_cases i <;> simp [exampleMem, exampleA, Finsupp.update_apply]
  · intro i
    fin_cases i <;> simp [exampleMem, exampleTarget, Finsupp.update_apply]

theorem example_fits : Small 2 exampleA exampleTarget := by
  constructor
  · intro j i
    fin_cases j <;> fin_cases i <;> decide
  · intro i
    fin_cases i <;> decide

/-- Two pivots. The first denominator is 2. The second residual is
(3,3), giving the final denominator 9 and target (0,0). The input and
output are adjacent and the word past the end is preserved. -/
theorem two_pivots (s : Mem) :
    Runs exampleWindow fullText (exampleMem s) 334 (fullWrites 264 2 2)
      (fun u => u 214 = 9 ∧ u 264 = 1 ∧ u 265 = -1 ∧ u 266 = 3 ∧ u 267 = 3 ∧
        u 268 = 0 ∧ u 269 = 0 ∧ u 263 = -3 ∧ u 270 = s 270) := by
  apply (full_runs example_layout (example_input s) example_fits (by decide)).result
  intro u fr h
  obtain ⟨den, cols, target, _, _, _, original⟩ := h.read
  refine ⟨den.trans ?_, (cols 0 0).trans ?_, (cols 0 1).trans ?_, (cols 1 0).trans ?_,
    (cols 1 1).trans ?_, (target 0).trans ?_, (target 1).trans ?_, original.target 1,
    (fr 270 ?_).trans ?_⟩
  all_goals first
    | decide
    | simp [exampleMem, Finsupp.update_apply]

#print axioms zero_scale_runs
#print axioms self_project_runs
#print axioms no_pivots
#print axioms two_pivots

end CVPRelease.GramRAM
