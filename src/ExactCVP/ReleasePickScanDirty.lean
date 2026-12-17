import ExactCVP.ReleasePickScanBoundary

/-! # Realizability on arbitrary uncleared scratch and output registers -/

namespace CVPRelease.PickScan

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)


/-- A logical fixture for a block of caller-supplied input words. -/
private theorem install (dirty : Memory) (base : ℕ) (xs : List ℤ) :
    ∃ u, WordsAt u base xs ∧ SameOutside (rg base xs.length) dirty u := by
  induction xs generalizing base with
  | nil => exact ⟨dirty, wordsAt_nil _ _, SameOutside.refl _ _⟩
  | cons x xs ih =>
    obtain ⟨v, tail, f⟩ := ih (base+1)
    refine ⟨v.update base x, wordsAt_cons.mpr ⟨by simp, ?_⟩, ?_⟩
    · intro r
      rw [Finsupp.update_apply, ite_eq_right (show base+1+r.val ≠ base by omega)]
      exact tail r
    · intro r hr
      rw [mem_rg, List.length_cons] at hr
      rw [Finsupp.update_apply, ite_eq_right (show r ≠ base by omega)]
      exact f r (by rw [mem_rg]; omega)

def sampleLayout (base : ℕ) : Arrays := ⟨base,5,base+16,1⟩

theorem sample_apart {base : ℕ} (high : 256 < base) : Apart (sampleLayout base) 4 pairWrites := by
  constructor <;> intro j <;>
    simp only [sampleLayout, Arrays.num, Arrays.den, mem_pair] <;> omega

/-- A diagonal of a four-by-four array, with unrelated large or negative
off-diagonal words and contiguous denominators immediately following it. -/
theorem dirty_input {base : ℕ} (high : 256 < base) (dirty : Memory) :
    ∃ u, PairInput sample (sampleLayout base) variance 4 1 u ∧
      (∀ r ∈ pairWrites, u r = dirty r) := by
  let payload : List ℤ := [12, -7, 0, -21, 99, 21, 55, 55, 55, 55, 0, -6, -6, -6, -6, 4,
    6, 7, 11, 2]
  obtain ⟨v, data, f⟩ := install dirty base payload
  let desc : List ℤ := [base,5,↑(base+16),1,4,4,↑(Pick.N 4),↑(power 4 1),
    variance.num,variance.den]
  obtain ⟨u, regs, g⟩ := install v 200 desc
  have keep (r : ℕ) (hr : 256 < r) : u r = v r :=
    g r (by rw [mem_rg, show desc.length = 10 from rfl]; omega)
  simp only [desc, wordsAt_cons, wordsAt_nil, and_true] at regs
  obtain ⟨nb, ns, db, ds, len, rank, dy, pow, sn, sd⟩ := regs
  refine ⟨u, ⟨⟨nb, ns, db, ds, len, ?_, ?_⟩, rank, dy, pow, sn, sd⟩, ?_⟩
  · intro j
    change u (base+j.val*5) = _
    rw [keep _ (by omega)]
    have val := data ⟨j.val*5, by change j.val*5 < 20; omega⟩
    fin_cases j <;> exact val
  · intro j
    change u (base+16+j.val*1) = _
    rw [Nat.mul_one, Nat.add_assoc, keep _ (by omega)]
    have val := data ⟨16+j.val, by change 16+j.val < 20; omega⟩
    fin_cases j <;> exact val
  · intro r hit
    rw [mem_pair] at hit
    rw [g r (by rw [mem_rg, show desc.length = 10 from rfl]; omega)]
    exact f _ (by rw [mem_rg]; omega)

/-- An exact 130-instruction host run, with both ordered schedules
and the entire input available again on return. -/
theorem dirty_pair {base : ℕ} (high : 256 < base) (dirty : Memory) :
    let d := sampleLayout base
    let lo := Pick.lowerCut values varianceValue 4 1
    let hi := Pick.upperCut values varianceValue 4 1
    ∃ u, PairInput sample d variance 4 1 u ∧ (∀ r ∈ pairWrites, u r = dirty r) ∧
      ∀ entry : State, entry.mem = u → entry.halted = false →
      ∃ z, z.mem 33 = 1 ∧ z.mem 20 = 4 ∧ z.mem 34 = 3 ∧ PairInput sample d variance 4 1 z.mem ∧
        ∀ P, At P entry.pc (fragment ctl (lowered pair) entry.pc) →
          Execution (pairWindow sample d variance 4 1) pair pairWrites P entry z 130
            (visitsCost values varianceValue 4 1) (entry.pc+68) ∧
          PairSchedule P entry sample d variance 4 1 lo hi := by
  intro d lo hi
  obtain ⟨u, h, dirtyRegs⟩ := dirty_input high dirty
  refine ⟨u, h, dirtyRegs, fun entry hm live => ?_⟩
  obtain ⟨z, ⟨out, keep⟩, go⟩ := pair_trace (sample_apart high) sample_exact variance_exact
    (entry := entry) (hm.symm ▸ h) live
  obtain ⟨_, _, low, up, score, steps⟩ := score_values
  refine ⟨z, ?_, ?_, ?_, keep, fun P code => ?_⟩
  · rw [out.lo, low]; rfl
  · rw [out.hi, up]; rfl
  · rw [out.gap, score]; rfl
  · have e := go P code _ le_rfl
    rw [steps] at e
    exact e

#print axioms dirty_input
#print axioms dirty_pair

end CVPRelease.PickScan
