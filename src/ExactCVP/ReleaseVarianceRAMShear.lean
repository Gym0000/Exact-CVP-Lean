import ExactCVP.ReleaseVarianceRAMReader

/-! # A nontrivial level and two coincident source arrays -/

namespace CVPRelease.VarianceRAM

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open ScalarBounds (ratBits tapeBound)
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)

open CVP.BinaryFiber LevelReuse RationalChart

/-- At level four the first column has made two visits and the next
column one. Identical d and e therefore produce distinct reduced pairs. -/
def diagonal : Cache (15*1+1) where
  denominator := 3
  before _ := 3
  entries _ _ := 3
  target _ := 0

def sheared (M : Maps (15*1) 1) : Data 2 :=
  fields diagonal M 4 (by decide) (Exact.integer 2)

theorem shear_values (M : Maps (15*1) 1) :
    let x := sheared M
    x.delta 0 = 4 ∧ x.delta 1 = 2 ∧ x.fieldBits = 3 ∧
      qw (x.q 0) = [9,8] ∧ qw (x.q 1) = [9,2] ∧ x.peak 2 = 4 := by
  have eq : sheared M = sheared (RationalReader.blanks 1 1) := fields_independent ..
  rw [eq]
  decide

def sharedBases : Bases := ⟨258, 258, 260, 262⟩

theorem shared_separate : Separate sharedBases 2 := by
  exact ⟨by decide, by decide, by decide, by decide, apart_disjoint (Or.inr (by decide)),
    apart_disjoint (Or.inr (by decide)), apart_disjoint (Or.inr (by decide))⟩

/-- A single physical source of two words provides both d and e.
The pair buffer begins immediately after the shear diagonal. -/
theorem shear_run (M : Maps (15*1) 1) {m : Memory} {p : ℕ}
    (desc : WordsAt m 200 [258, 258, 260, 3, 2, 1])
    (cut : m 251 = 2) (dst : m 252 = 262) (prec : m 255 = (p : ℤ))
    (arrays : WordsAt m 258 [3, 3, 4, 2]) :
    Runs (window sharedBases 2 3 p) text m (ticks 2 3) (writes 262 2) (fun u =>
      WordsAt u 262 [9, 8, 9, 2] ∧ u 212 = 4 ∧ u 254 = (tapeBound 4 p : ℤ) ∧
        WordsAt u 258 [3, 3, 4, 2] ∧ Input (sheared M) sharedBases p u) := by
  obtain ⟨s0, s1, field, q0, q1, peak⟩ := shear_values M
  have h : Input (sheared M) sharedBases p m := by
    apply input_iff.mpr
    change WordsAt m 258 ([3,3] ++ [4,2]) at arrays
    obtain ⟨de, delta⟩ := ReverseRAM.array_append.mp arrays
    refine ⟨desc, cut, dst, prec, de, de, ?_⟩
    apply CenterRAM.coord_fields.mpr
    rw [wordsAt_cons, wordsAt_cons] at delta
    intro i
    fin_cases i
    · exact delta.1.trans s0.symm
    · exact delta.2.1.trans s1.symm
  apply (runs (tight shared_separate 3 p) h field.le).result
  intro u f o
  have r0 := o.pairs 0
  have r1 := o.pairs 1
  rw [q0] at r0
  rw [q1] at r1
  rw [o.prog.peak, o.stride, peak]
  refine ⟨?_, rfl, rfl, ?_, o.input⟩
  · change WordsAt u 262 ([9,8] ++ [9,2])
    exact ReverseRAM.array_append.mpr ⟨r0, r1⟩
  · intro i
    have hi : i.val < 4 := i.isLt
    refine (keep_high f (by omega) ?_).trans (arrays i)
    change 258+i.val ∉ rg 262 (2*2)
    rw [mem_rg]
    omega

#print axioms diagonal
#print axioms sheared
#print axioms shear_values
#print axioms shear_run

end CVPRelease.VarianceRAM
