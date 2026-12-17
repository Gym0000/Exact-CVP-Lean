import ExactCVP.ReleaseCutGramTests

/-! # A nonintegral query from an explicitly cleared source -/

namespace CVPRelease.CutGram

open LinftySVP.Algorithm (Memory State Program run)
open LinftySVP.Algorithm.Structured (At)
open RSA.RAM.Lib.Compose (Runs apart_disjoint)
open GramRAM

/-- The public denominator product is four. -/
def testBasis : Spec.Basis 2 2 := Matrix.of ![![1/2,1], ![-1/2,2]]
def testVector : Fin 2 → ℚ := ![2,-3]

theorem test_rank : LinearIndependent ℚ testBasis.col := by
  rw [CVPBase.linearIndependent_iff_gsLengthSq_pos]
  intro j
  rw [← RationalChart.Exact.lengthSq_eq]
  fin_cases j <;> decide +kernel

/-- Clear the source to the columns (2,-2), (4,8) and target (8,-12).
Leave old output, scratch and all other registers arbitrary. The first
pivot gives a scale of 8, so the decoder divides the active words by 32. -/
theorem fractional_query (x : Memory) :
    let a := ((x.update 210 2).update 211 264).update 212 258
    let b := ((a.update 216 2).update 258 2).update 259 (-2)
    let c := ((b.update 260 4).update 261 8).update 262 8
    let s := (c.update 263 (-12)).update 217 1
    let w := (Spec.cvpBits testBasis testVector).length
    Runs (window 264 258 2 2 w) cutText s 228 (writes 264 2 2) (fun u =>
      Readback 264 258 testBasis testVector 1 u ∧
      u 214 = 8 ∧ u 216 = 1 ∧ u 217 = 0 ∧ u 266 = 48 ∧ u 267 = 48 ∧
      u 268 = -16 ∧ u 269 = -16 ∧
      (∀ r, readProjection u 4 2 1 r 0 = 3/2) ∧ ∀ r, readTarget u 4 2 r = -1/2) := by
  intro a b c s w
  have input : CutInput 264 258 (GramScale.columns testBasis testVector)
      (GramScale.rhs testBasis testVector) 1 s := by
    refine ⟨⟨?_, ?_, ?_, ?_, packed_iff.mpr ⟨?_, ?_⟩⟩, ?_⟩
    · simp [s, c, b, a, Finsupp.update_apply]
    · simp [s, c, b, a, Finsupp.update_apply]
    · simp [s, c, b, a, Finsupp.update_apply]
    · simp [s, c, b, Finsupp.update_apply]
    · intro j r
      fin_cases j <;> fin_cases r <;> simp [s, c, b, Finsupp.update_apply] <;> decide +kernel
    · intro r
      fin_cases r <;> simp [s, c, Finsupp.update_apply] <;> decide +kernel
    · simp [s]
  have lay := layout w example_layout.pLow example_layout.qLow example_layout.sep
  apply (query_runs lay input (by decide) test_rank le_rfl).result
  rintro u _ ⟨done, out⟩
  have h := out.snapshot
  refine ⟨out, h.denom.trans ?_, h.count, done.exhausted,
    (h.ys.col 1 0).trans ?_, (h.ys.col 1 1).trans ?_, (h.ys.target 0).trans ?_,
    (h.ys.target 1).trans ?_, ?_, ?_⟩
  all_goals try decide +kernel
  · intro r
    exact (congrFun (read_column h 4 (0 : Fin (2-1))) r).trans (by fin_cases r <;> decide +kernel)
  · intro r
    exact (congrFun (read_target h 4 (by decide)) r).trans (by fin_cases r <;> decide +kernel)

def line : Spec.Basis 2 1 := Matrix.of ![![1/2], ![-1/2]]
def outsideVector : Fin 2 → ℚ := ![1/2,0]

/-- A relocated full cut with an empty suffix but a nonzero target.
The output precedes the source, and both the preceding code and
continuation are arbitrary. -/
theorem relocated_outside (x : Memory) (time peak : ℕ) (pre rest : Program) :
    let a := ((x.update 210 2).update 211 258).update 212 262
    let b := ((a.update 216 1).update 262 4).update 263 (-4)
    let c := ((b.update 264 4).update 265 0).update 217 1
    let s : State := ⟨pre.length, c, false, time, peak⟩
    let P := pre ++ (cutProgram pre.length ++ rest)
    ∃ z, run P 149 s = PMF.pure z ∧ z.pc = pre.length+86 ∧ z.halted = false ∧
      z.mem 211 = 260 ∧ z.mem 214 = 32 ∧ z.mem 216 = 0 ∧ z.mem 217 = 0 ∧
      z.mem 260 = 64 ∧ z.mem 261 = 64 ∧
      readTarget z.mem 8 2 = RationalChart.projectOff line 1 outsideVector ∧
      (∀ r, readTarget z.mem 8 2 r = 1/4) ∧ ∀ fuel, run P (149+fuel) s = run P fuel z := by
  intro a b c s P
  have ind : LinearIndependent ℚ line.col := by
    rw [CVPBase.linearIndependent_iff_gsLengthSq_pos]
    intro j
    rw [← RationalChart.Exact.lengthSq_eq]
    fin_cases j
    decide +kernel
  have input : CutInput 258 262 (GramScale.columns line outsideVector)
      (GramScale.rhs line outsideVector) 1 s.mem := by
    refine ⟨⟨?_, ?_, ?_, ?_, packed_iff.mpr ⟨?_, ?_⟩⟩, ?_⟩
    · simp [s, c, b, a, Finsupp.update_apply]
    · simp [s, c, b, a, Finsupp.update_apply]
    · simp [s, c, b, a, Finsupp.update_apply]
    · simp [s, c, b, Finsupp.update_apply]
    · intro j r
      fin_cases j
      fin_cases r <;> simp [s, c, b, Finsupp.update_apply] <;> decide +kernel
    · intro r
      fin_cases r <;> simp [s, c, Finsupp.update_apply] <;> decide +kernel
    · simp [s, c]
  have here : At P s.pc (cutProgram s.pc) := by
    simpa only [Nat.zero_add] using (At.self P).right.left
  obtain ⟨_, _, z, h, out, _, _, tgt, _⟩ :=
    client (by decide : 257 < 258) (by decide : 257 < 262) (apart_disjoint (.inr le_rfl))
      input le_rfl ind rfl here
  have done := out.snapshot
  rw [show Twice.inputDen line outsideVector = 8 by decide +kernel] at tgt
  refine ⟨z, h.law, h.pc, h.live, done.pivot, done.denom.trans ?_, done.count,
    h.placed.result.exhausted, (done.ys.target 0).trans ?_, (done.ys.target 1).trans ?_,
    tgt, ?_, h.resume⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro r
    exact (congrFun (read_target done 8 le_rfl) r).trans (by fin_cases r <;> decide +kernel)

#print axioms fractional_query
#print axioms relocated_outside
end CVPRelease.CutGram
