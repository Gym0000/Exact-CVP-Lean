import ExactCVP.ReleaseVarianceRAMReader
import ExactCVP.ReleaseVarianceRAMPacked

/-! # Full prefix of a prepared two-column chart -/

namespace CVPRelease.VarianceRAM

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open ScalarBounds (ratBits tapeBound)
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)

open LevelReuse RationalChart

def testBasis : Spec.Basis 2 (15*0+2) :=
  fun i j => if i.val = j.val then (if i.val = 0 then Exact.integer 2 else Exact.integer 3)
    else Exact.zero

def testData := fields (prepare testBasis (fun _ => Exact.zero))
  (RationalReader.blanks 0 2) 0 (by decide : 2 ≤ 15*0+2) (Exact.integer 12)

theorem test_full : LinearIndependent ℚ testBasis.col := by
  apply Fintype.linearIndependent_iff.mpr
  intro f h i
  have e := congrFun h i
  fin_cases i <;> norm_num [Finset.sum_apply, Fin.sum_univ_succ, Matrix.col, testBasis,
    Exact.integer_eq, Exact.zero_eq] at e ⊢ <;> exact e

theorem test_fields :
    testData.D = 1 ∧ testData.d 0 = 1 ∧ testData.d 1 = 4 ∧
    testData.e 0 = 4 ∧ testData.e 1 = 36 ∧ testData.delta 0 = 1 ∧
    testData.delta 1 = 1 ∧ testData.fieldBits = 6 := by decide

theorem test_pairs :
    qw (testData.q 0) = [3, 1] ∧ qw (testData.q 1) = [4, 3] ∧ testData.peak 2 = 3 := by
  decide

theorem test_reader :
    RationalReader.width testBasis (by decide : 2 ≤ 15*0+2) 0 (Exact.integer 12) = 3 :=
  (prepared_peak (RationalReader.blanks 0 2) 0 (by decide : 2 ≤ 15*0+2)
    (Exact.integer 12) (fun _ => Exact.zero) test_full).symm.trans test_pairs.2.2

theorem full_cut (dirty : Memory) :
    let a := packed 258 2
    ∃ m, Input testData a 1 m ∧ m 254 = dirty 254 ∧
      Runs (window a 2 6 1) text m (ticks 2 6) (writes a.qs 2) (fun u =>
        WordsAt u a.qs [3, 1, 4, 3] ∧ u 212 = 3 ∧ u 254 = (tapeBound 3 1 : ℤ) ∧
        u 213 = ((2*tapeBound 3 1 : ℕ) : ℤ) ∧
        u 212 = (RationalReader.width testBasis (by decide : 2 ≤ 15*0+2) 0
          (Exact.integer 12) : ℤ)) := by
  intro a
  obtain ⟨m, h, _, _, _, old, _⟩ := packed_input (by decide : 256 < 258) testData 1 dirty
  have bound : testData.fieldBits = 6 := test_fields.2.2.2.2.2.2.2
  refine ⟨m, h, old, ?_⟩
  apply (runs (tight (packed_separate (by decide : 256 < 258) 2) 6 1) h bound.le).result
  intro u _ out
  obtain ⟨a0, a1, w⟩ := test_pairs
  have fst := out.pairs 0
  have snd := out.pairs 1
  rw [a0] at fst
  rw [a1] at snd
  refine ⟨?_, ?_⟩
  · change WordsAt u a.qs ([3,1] ++ [4,3])
    exact ReverseRAM.array_append.mpr ⟨fst, snd⟩
  · rw [out.prog.peak, out.stride, out.total, w, test_reader]
    exact ⟨rfl, rfl, rfl, rfl⟩

#print axioms testBasis
#print axioms testData
#print axioms test_full
#print axioms test_fields
#print axioms test_reader
#print axioms full_cut

end CVPRelease.VarianceRAM
