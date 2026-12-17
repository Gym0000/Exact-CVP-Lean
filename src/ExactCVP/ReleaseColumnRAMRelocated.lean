import ExactCVP.ReleaseColumnRAMPacked
import ExactCVP.ReleaseColumnRAMBoundary

/-! # Dirty-destination and large-header boundary executions -/

namespace CVPRelease.ColumnRAM

open LinftySVP.Algorithm (bits addressBits Memory State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis cvpBits)
open CVP.Parameters (Schedule)

open LinftySVP.Algorithm (WellFormed space)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Algorithm (execute loadBits init)
open SafeStart (free)

namespace Boundary

def signedRows : Split.IntTable 2 3 := ![![-7,0,11], ![5,-20,3]]
def signedTarget : Fin 2 → ℤ := ![-9,42]

/-- Only the actual input cells are changed. The destination, control,
temporary words, product register and all other addresses are arbitrary. -/
noncomputable def fixture (v : Memory) : Memory :=
  let a := ((v.update 200 3).update 204 2).update 206 258
  let b := ((a.update 258 (-7)).update 259 0).update 260 11
  let d := ((b.update 261 5).update 262 (-20)).update 263 3
  (d.update 264 (-9)).update 265 42

theorem fixture_ok (v : Memory) :
    Source 258 signedRows signedTarget (fixture v) ∧
    (∀ a ≥ 266, fixture v a = v a) ∧ fixture v 220 = v 220 := by
  have args : Args 258 2 3 (fixture v) := by
    constructor <;> simp [fixture, Finsupp.update_apply]
  have words : WordsAt (fixture v) 258 (packed signedRows signedTarget) := by
    rw [show packed signedRows signedTarget = [-7,0,11,5,-20,3,-9,42] by decide +kernel]
    simp [wordsAt_cons, fixture, Finsupp.update_apply]
  obtain ⟨mat, rhs⟩ := packed_iff.mp words
  refine ⟨⟨args,mat,rhs⟩, ?_, by simp [fixture, Finsupp.update_apply]⟩
  intro a ha
  have ne (i : ℕ) (lt : i < 266) : a ≠ i := by omega
  simp (disch := decide) [fixture, Finsupp.update_apply, ne]

/-- The placement at 17 runs in front of an arbitrary suffix with
arbitrary incoming clocks. Even an old negative destination is legal. -/
theorem relocated (v : Memory) (time peak : ℕ) (rest : Program) :
    let P := List.replicate 17 (.halt : LinftySVP.Algorithm.Instr) ++ (transposeCode 17 ++ rest)
    let x : State := ⟨17, fixture v, false, time, peak⟩
    ∃ z, run P 103 x = PMF.pure z ∧ z.pc = 50 ∧ z.halted = false ∧
      WordsAt z.mem 258 [-7,0,11,5,-20,3,-9,42] ∧
      WordsAt z.mem 266 [-7,5,0,-20,11,3,-9,42] ∧
      z.mem 220 = v 220 ∧ z.mem 217 = 274 ∧ (∀ a ≥ 274, z.mem a = v a) ∧
      z.time ≤ time + 36256 ∧ ∀ k, run P (103+k) x = run P k z := by
  intro P x
  obtain ⟨source, high, keep⟩ := fixture_ok v
  have left : Edge.FitsTable 6 signedRows := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  have right : Edge.Fits 6 signedTarget := by
    intro i
    fin_cases i <;> decide +kernel
  have here : At P 17 (transposeCode 17) := (At.self P).right.left
  obtain ⟨z, exec, out, law, pc, live, charge, resume⟩ :=
    transpose_placed (x := x) (by decide : 257 < 258) source left right rfl here
  have data := out.words
  rw [show packed signedRows signedTarget = [-7,0,11,5,-20,3,-9,42] by decide +kernel,
    show packed (fun j i => signedRows i j) signedTarget =
      [-7,5,0,-20,11,3,-9,42] by decide +kernel] at data
  have cost : (cacheWindow 258 2 3 6).unit 50 * 103 = 36256 := by decide +kernel
  refine ⟨z, law, pc, live, data.1, data.2, (exec.frame _ (by rw [mem_transpose]; decide)).trans keep,
    out.pointers.next, ?_, charge.trans_eq (congrArg (time + ·) cost), resume⟩
  intro a ha
  exact (exec.frame a (by rw [mem_transpose]; omega)).trans (high a (by omega))

/-- The main prologue is actually selected. The rank is exponentially
larger than the wire, but zero rows still require only 31 phase steps. -/
theorem huge_rank (B : Basis 0 (2^128)) (t : Fin 0 → ℚ) :
    let c : Schedule := ⟨0,100000⟩
    (cvpBits B t).length = 262 ∧ ∃ x z, Client c B t (fixed c) x z ∧
      run (fixed c) 31 x = PMF.pure z ∧ z.mem 30 = 1 ∧ z.mem 31 = 129 ∧
      z.mem 200 = ↑(2^128 : ℕ) ∧ z.mem 219 = ↑((2^128 : ℕ)/10) ∧
      z.mem 220 = 1 ∧ z.mem 217 = x.mem 206 ∧ Guest.Clean (x.mem 206).toNat z.mem := by
  intro c
  have q : 100000 ≤ c.q := le_rfl
  have main : Regime.main c (2^128) = true := (Branch.large_iff q).mpr (by decide)
  obtain ⟨x, z, h, law, rank, den, next, _, clean⟩ := no_rows c B t (fun _ => q)
  have result := h.result
  have flag := result.protectedInput.branch.flag
  have log := (result.protectedInput.branch.positive (by decide)).log
  have width := result.selected
  rw [main] at flag
  rw [SafeStart.initialWidth, ite_eq_left main] at width
  refine ⟨?_, x, z, h, law, flag, log, rank, width, den, next, clean⟩
  rw [Wire.cvpBits_zero_rows_length, Nat.size_pow]

#print axioms fixture_ok
#print axioms relocated
#print axioms huge_rank
end Boundary
end CVPRelease.ColumnRAM
