import ExactCVP.ReleaseGridArgsBoundary

/-! # Arbitrary callers and concrete tests of the relocated fragments -/

namespace CVPRelease.GridArgs

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open scoped RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open Edge (ExactRun)
open Spec (Basis Coeff)
open CVP.Parameters (Schedule hot cold labels table)

open LinftySVP.Algorithm (space run_one)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open DenomRAM (addrLen addrLen_eq)
open GridRAM (WriteBound)


theorem code_shift (pc : ℕ) : code pc = (code 0).map (GridRAM.moveJump pc) :=
  regular.shift pc

theorem tolerance_shift (pc : ℕ) : toleranceCode pc = toleranceCode 0 := rfl

theorem embedded (pre post : Program) :
    At (pre ++ code pre.length ++ post) pre.length (code pre.length) := by
  intro i hi
  rw [List.getElem?_append_left (by rw [List.length_append]; omega),
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem tolerance_embedded (pre post : Program) :
    At (pre ++ toleranceCode pre.length ++ post) pre.length (toleranceCode pre.length) := by
  intro i hi
  rw [List.getElem?_append_left (by rw [List.length_append]; omega),
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

namespace Boundary
open GridRAM.Boundary (sample padded)

/-- Start with arbitrary memory and overwrite exactly the five caller words. -/
noncomputable def fixture (s : Memory) :=
  ((((s.update 240 1).update 251 1).update 231 176).update 105
    236559543611375443529422694863835861061585192213081489408).update 224 4096

theorem fixture_input (s : Memory) : Input ⟨1,1⟩ 1 (height sample) 4096 (fixture s) := by
  rw [height, MoveCount.Boundary.sample_h]
  have count : Moves.repetitions 176 (hot ⟨1,1⟩ 1) 4 =
      236559543611375443529422694863835861061585192213081489408 := by decide +kernel
  constructor <;> simp [fixture, Finsupp.update_apply, count]

/-- The existing 2-by-1 signed basis produces H = 176. All 132 shift
iterations execute, with the label exponent equal to zero. -/
theorem relocated (s : Memory) (time peak : ℕ) (rest : Program) :
    let P := List.replicate 1024 (.halt : LinftySVP.Algorithm.Instr) ++ (code 1024 ++ rest)
    let x : State := ⟨1024, fixture s, false, time, peak⟩
    ∃ z, run P 692 x = PMF.pure z ∧ z.pc = 1064 ∧ z.halted = false ∧
      z.time ≤ time + 698522945 ∧ WritePrefix P x 692 writes ∧
      z.mem 120 = 1 ∧ z.mem 121 = 0 ∧ z.mem 122 = 0 ∧ z.mem 123 = 1 ∧
      z.mem 124 = 1 ∧ z.mem 125 = 128 ∧ z.mem 126 = 224 ∧ z.mem 127 = 43449126116917248 ∧
      z.mem 105 = 236559543611375443529422694863835861061585192213081489408 ∧
      z.mem 224 = 4096 ∧ High s z.mem ∧
      ∀ fuel, run P (692+fuel) x = run P fuel z := by
  intro P x
  have here : At P 1024 (code 1024) := padded 1024 _ rest
  obtain ⟨z, call, out, law, pc, live, cost, _, more⟩ :=
    placed_run (x := x) (fixture_input s) rfl here
  have t : ticks ⟨1,1⟩ 1 = 692 := by decide +kernel
  have fee : timeBudget 1 (height sample) (1:ℕ).size (addrLen 1024) = 698522945 := by
    rw [height, MoveCount.Boundary.sample_h]
    decide +kernel
  have high0 : High s (fixture s) := by
    intro a ha
    simp [fixture, Finsupp.update_apply, show a ≠ 240 by omega, show a ≠ 251 by omega,
      show a ≠ 231 by omega, show a ≠ 105 by omega, show a ≠ 224 by omega]
  have ctr := out.counters
  have coldVal := ctr.shorter
  have hotVal := out.input.total
  rw [height, MoveCount.Boundary.sample_h] at coldVal hotVal
  rw [t] at law more
  change z.time ≤ time + timeBudget 1 (height sample) (1:ℕ).size (addrLen 1024) at cost
  rw [fee] at cost
  refine ⟨z, law, pc, live, cost, by rw [← t]; exact call.frame, ctr.upper, ctr.lower, ctr.tags,
    ctr.hotTable, ctr.coldTable, ctr.trials, ctr.forest, ?_, ?_, out.input.base,
    high0.trans (high call.path.frame), more⟩
  · rw [coldVal]; decide +kernel
  · rw [hotVal]; decide +kernel

/-- An unrelated placement of the three-instruction handoff. -/
theorem tolerance_relocated (s : Memory) (time peak : ℕ) (rest : Program)
    (tags : s 122 = 2) (num : s 132 = 6) (den : s 133 = 8) :
    let P := List.replicate 17 (.halt : LinftySVP.Algorithm.Instr) ++ (toleranceCode 17 ++ rest)
    let x : State := ⟨17, s, false, time, peak⟩
    ∃ z, run P 3 x = PMF.pure z ∧ z.pc = 20 ∧ z.halted = false ∧
      z.mem 134 = 12 ∧ z.mem 135 = 8 ∧ SameOutside toleranceWrites s z.mem ∧
      z.time ≤ time + 120034802688 ∧ ∀ fuel, run P (3+fuel) x = run P fuel z := by
  intro P x
  have here : At P 17 (toleranceCode 17) := padded 17 _ rest
  obtain ⟨z, _, out, law, pc, live, cost, _, _, fr, resume⟩ :=
    tolerance_placed (u := x) (c := ⟨1,1⟩) (n := 200000) (x := 6) (y := 8)
      tags ⟨num, den⟩ (by decide) (by decide) rfl here
  have fee : toleranceTime 200000 (6:ℕ).size (8:ℕ).size (addrLen 17) = 120034802688 :=
    by decide +kernel
  refine ⟨z, law, pc, live, out.target.1, out.target.2, fr, ?_, resume⟩
  rw [← fee]
  exact cost

end Boundary

#print axioms embedded
#print axioms tolerance_embedded
#print axioms Boundary.relocated
#print axioms Boundary.tolerance_relocated

end CVPRelease.GridArgs
