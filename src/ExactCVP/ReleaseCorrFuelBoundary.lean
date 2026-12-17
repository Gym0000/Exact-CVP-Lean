import ExactCVP.ReleaseCorrFuelFull

/-! # Regression cases with arbitrary old scratch and live continuations -/

namespace CVPRelease.CorrFuel

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add Instr)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis)
open scoped RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

namespace Boundary

/-- The denominators share a factor, and the next pair is a target field. -/
def sample : Basis 1 2 := Matrix.of fun _ j =>
  if j.val = 0 then ⟨-1,4,by decide,by decide⟩ else ⟨1,6,by decide,by decide⟩

theorem fields : Spec.basisFields sample = [1,2,-1,4,1,6] := by decide +kernel
theorem field_bits : Grid.entryBits sample = 3 := by decide +kernel
theorem common : SquareQuery.common sample = 24 := by decide +kernel

/-- Computing with the raw numerator would give 20 instead of 18. -/
theorem cancellation :
    (36:ℚ)/100 = 9/25 ∧ (36:ℕ).size = 6 ∧ ((36:ℚ)/100).num.natAbs.size = 4 ∧
    CleanList.cap sample 0 (36/100) = 18 ∧ CleanList.cap sample 8 (9/25) = 22 := by
  decide +kernel

noncomputable def fixture (s : Memory) : Memory :=
  let v := (((s.update 120 1).update 121 2).update 130 258).update 131 0
  let w := (((v.update 132 36).update 133 100).update 134 266).update 135 1
  let u := (((w.update 258 1).update 259 2).update 260 (-1)).update 261 4
  (((u.update 262 1).update 263 6).update 264 (-3)).update 265 11

theorem installed (s : Memory) :
    Args 1 2 258 0 36 100 (fixture s) ∧ WordsAt (fixture s) 258 (Spec.basisFields sample) ∧
    (fixture s) 134 = 266 ∧ (fixture s) 135 = 1 ∧ (fixture s) 265 = 11 := by
  rw [fields]
  refine ⟨⟨⟨?_,?_,?_⟩,?_,?_,?_⟩,?_,?_,?_,?_⟩ <;>
    simp [fixture, Finsupp.update_apply, wordsAt_cons]

/-- The result retains all the lengths including the zero length of d,
the canonical pair, and the original unreduced inputs. -/
theorem relocated (s : Memory) (time peak : ℕ) (rest : Program) :
    let P := List.replicate 17 (.halt : Instr) ++ (code 17 ++ rest)
    let v : State := ⟨17, fixture s, false, time, peak⟩
    ∃ k z, k ≤ 382 ∧ run P k v = PMF.pure z ∧ z.pc = 119 ∧ z.halted = false ∧
      z.mem 220 = 24 ∧ z.mem 221 = 5 ∧ z.mem 222 = 0 ∧ z.mem 223 = 4 ∧
      z.mem 224 = 9 ∧ z.mem 225 = 25 ∧ z.mem 126 = 18 ∧
      z.mem 132 = 36 ∧ z.mem 133 = 100 ∧ z.mem 265 = 11 ∧
      (∀ j ≤ k, ∀ b ∈ (run P j v).support, Kept v.mem b.mem) ∧
      ∀ fuel, run P (k+fuel) v = run P fuel z := by
  intro P v
  have here : At P 17 (code 17) := (At.self P).right.left
  obtain ⟨args,data,_,_,target⟩ := installed s
  obtain ⟨z,k,h⟩ := placed_run (v := v) (q := 36/100) (by decide : 257 < 258)
    args data (by decide) (by norm_num) rfl here
  have cost := h.cost
  rw [field_bits] at cost
  have a := h.result.common.product
  have b := h.result.common.length
  rw [common] at a b
  have out := h.result.cap
  rw [cancellation.2.2.2.1] at out
  exact ⟨k,z,cost,h.paid.law,h.pc,h.paid.live,a,b,h.result.depth,
    h.result.quotient.length.trans (by decide +kernel),
    h.result.quotient.num.trans (by decide +kernel),
    h.result.quotient.den.trans (by decide +kernel),out,h.input.num,h.input.den,
    ((kept h.paid.frame).high 265 (by decide)).trans target,
    fun _ hj _ hb => h.preserved hj hb,h.paid.resume⟩

/-- Empty product, full cancellation and a depth equal to a power of two. -/
theorem empty {s : Memory} (A : Basis 0 3) (args : Args 0 3 258 8 64 64 s)
    (data : WordsAt s 258 [0,3]) :
    Runs (window 0 3 0 258 4 14) text s 369 writes
      (fun z => z 220 = 1 ∧ z 221 = 1 ∧ z 222 = 4 ∧ z 223 = 1 ∧ z 126 = 11) := by
  have words : Spec.basisFields A = [0,3] := rfl
  rw [← words] at data
  have h := runs (q := 1) (by decide : 257 < 258) args data (by decide) (by norm_num)
  have size := (GridRAM.zero_bits_iff A).mpr (by decide)
  dsimp only at h
  rw [size] at h
  apply h.result
  intro z _ result
  have c := result.common.length
  have cap := result.cap
  rw [cap_eq, show SquareQuery.common A = 1 from rfl] at cap
  rw [show SquareQuery.common A = 1 from rfl] at c
  exact ⟨result.common.product,c,result.depth,result.quotient.length,cap⟩

#print axioms cancellation
#print axioms relocated
#print axioms empty

end Boundary
end CVPRelease.CorrFuel
