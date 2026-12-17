import ExactCVP.ReleaseCleanJointSample

/-! # Placed boundary tests with arbitrary initial scratch words -/

namespace CVPRelease.CleanJoint

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU,
  run → execute, bits → bitCount, addressBits → addrBits
open LinftySVP.Algorithm.Structured renaming At → AtPC, fragment → codeAt
open Split (IntTable)
open Spec (Basis Coeff)
open Represent (Bases Scaled ids ids_le)
open CleanList (representatives)
open TrimRAM (Params)
open Edge (ExactRun)

namespace Test

open Represent.Test (bases basis target rows expected X V)
variable {s : CPU} {P : Prog}

theorem decisions :
    (TrimRAM.selected (config 2 0 10) compactScores).map Fin.val = [0,1,2] ∧
    (TrimRAM.selected (config 1 0 0) compactScores).map Fin.val = [0,1] ∧
    (TrimRAM.selected (config 1 0 10) compactScores).map Fin.val = [] ∧
    (TrimRAM.selected (config 0 1 (-1)) compactScores).map Fin.val = [] := by decide

/-- The third score is exactly 36 + 6² * (10/8). All three rows pass. -/
theorem threshold_placed (v : Mem) (mem : s.mem = entry v 2 0 10)
    (live : s.halted = false) (code : AtPC P s.pc (program s.pc)) :
    ∃ z k, Placed (win 2 0 10) (s.pc+320) bases (config 2 0 10) 345
        basis target X V rows P s z k ∧
      z.pc = s.pc+320 ∧ z.mem 215 = 3 ∧ z.mem 220 = 36 ∧ z.mem 41 = 3 ∧
      WordsAt z.mem 305 [2,4,1] ∧ WordsAt z.mem 329 [36,36,81] ∧
      TrimRAM.readIDs z.mem = [0,1,2] ∧ TrimRAM.readRows 2 z.mem = expected ∧
      WordsAt z.mem 345 [-1,0,1,-1,-2,0] ∧
      ∀ j ≤ k, ∀ y ∈ (execute P j s).support, y.mem 295 = v 295 ∧
        y.mem 299 = v 299 ∧ y.mem 303 = v 303 ∧ y.mem 332 = v 332 ∧ y.mem 351 = v 351 := by
  obtain ⟨z, k, h⟩ := all_configs v 2 0 10 mem live code
  obtain ⟨count, low, ids, _, compact, _⟩ := handoff h
  have eq : answer (config 2 0 10) basis target rows = expected := (checked ..).trans rfl
  have out := h.result.trimmed
  have len : z.mem 41 = ((answer (config 2 0 10) basis target rows).length : ℤ) := out.length
  have read := out.physical.ids
  rw [Represent.Test.representatives, scores] at read
  have words := h.result.words
  dsimp only at words
  rw [eq] at words len
  refine ⟨z, k, h, h.phase.path.pc, count, low, len, ids, compact, read.trans decisions.1,
    out.read.trans eq, words, ?_⟩
  intro j hj y hy
  have keep := h.every j hj y hy
  rw [mem] at keep
  have old := Represent.Test.unused keep.original
  simp only [Finsupp.update_apply, OfNat.ofNat] at old
  exact ⟨old.1, old.2.1, old.2.2.1, (keep.scoreTail 3 (by rw [Represent.Test.representatives]; decide)
    (by decide)).trans (untouched v 2 0 10 332 (by decide)),
    (keep.outputTail 6 (by rw [eq]; decide) (by decide)).trans (untouched v 2 0 10 351 (by decide))⟩

/-- Margin zero keeps the two minima, exactly filling the public cap. -/
theorem equal_cap_placed (v : Mem) (mem : s.mem = entry v 1 0 0)
    (live : s.halted = false) (code : AtPC P s.pc (program s.pc)) :
    ∃ z k, Placed (win 1 0 0) (s.pc+320) bases (config 1 0 0) 345
        basis target X V rows P s z k ∧
      z.mem 22 = 2 ∧ z.mem 46 = 0 ∧ z.mem 41 = 2 ∧
      TrimRAM.readIDs z.mem = [0,1] ∧ WordsAt z.mem 345 [-1,0,1,-1] ∧ z.mem 349 = v 349 := by
  obtain ⟨z, k, h⟩ := all_configs v 1 0 0 mem live code
  have eq : answer (config 1 0 0) basis target rows = [![-1,0], ![1,-1]] := (checked ..).trans rfl
  have len : z.mem 41 = ((answer (config 1 0 0) basis target rows).length : ℤ) :=
    h.result.trimmed.length
  have read := h.result.trimmed.physical.ids
  rw [Represent.Test.representatives, scores] at read
  have words := h.result.words
  dsimp only at words
  rw [eq] at words len
  have diff := h.result.trimmed.physical.index.diff
  rw [Represent.Test.representatives, scores] at diff
  have tail : z.mem 349 = s.mem 349 := h.result.kept.outputTail 4 (by rw [eq]; decide) (by decide)
  rw [mem] at tail
  exact ⟨z, k, h, h.result.measured.2.1.trans (by decide), diff.trans (by decide),
    len, read.trans decisions.2.1, words, tail.trans (untouched v 1 0 0 349 (by decide))⟩

/-- Same threshold, cap reduced to two. Raw IDs survive rejection. -/
theorem overflow_placed (v : Mem) (mem : s.mem = entry v 1 0 10)
    (live : s.halted = false) (code : AtPC P s.pc (program s.pc)) :
    ∃ z k, Placed (win 1 0 10) (s.pc+320) bases (config 1 0 10) 345
        basis target X V rows P s z k ∧
      z.mem 46 = 1 ∧ z.mem 41 = 0 ∧ TrimRAM.readRows 2 z.mem = [] ∧
      z.mem 337 = 0 ∧ z.mem 338 = 1 ∧ z.mem 339 = 2 ∧
      ∀ j ≤ k, ∀ y ∈ (execute P j s).support, ∀ i < 16, y.mem (345+i) = v (345+i) := by
  obtain ⟨z, k, h⟩ := all_configs v 1 0 10 mem live code
  obtain ⟨_, count, empty, keep⟩ := h.overflow (by rw [raw]; decide)
  have ix := h.result.trimmed.physical.index
  have diff := ix.diff
  have ids := ix.raw
  rw [Represent.Test.representatives, scores] at diff ids
  refine ⟨z, k, h, diff.trans (by decide), count, empty, ids 0 (by decide),
    ids 1 (by decide), ids 2 (by decide), ?_⟩
  intro j hj y hy i hi
  rw [keep j hj y hy i hi, mem, untouched _ _ _ _ _ (by omega)]

/-- Signed numerator -1, denominator 8, and eighteen actual doublings. -/
theorem negative_placed (v : Mem) (mem : s.mem = entry v 0 1 (-1))
    (live : s.halted = false) (code : AtPC P s.pc (program s.pc)) :
    ∃ z k, Placed (win 0 1 (-1)) (s.pc+320) bases (config 0 1 (-1)) 345
        basis target X V rows P s z k ∧
      z.mem 22 = 262144 ∧ z.mem 46 = -262144 ∧ z.mem 41 = 0 ∧
      TrimRAM.readIDs z.mem = [] ∧ TrimRAM.readRows 2 z.mem = [] ∧ z.mem 345 = v 345 := by
  obtain ⟨z, k, h⟩ := all_configs v 0 1 (-1) mem live code
  have eq : answer (config 0 1 (-1)) basis target rows = [] := (checked ..).trans rfl
  have diff := h.result.trimmed.physical.index.diff
  have ids := h.result.trimmed.physical.ids
  rw [Represent.Test.representatives, scores] at diff ids
  have len : z.mem 41 = ((answer (config 0 1 (-1)) basis target rows).length : ℤ) :=
    h.result.trimmed.length
  rw [eq] at len
  have tail : z.mem 345 = s.mem 345 := h.result.kept.outputTail 0 (by rw [eq]; decide) (by decide)
  rw [mem] at tail
  exact ⟨z, k, h, h.result.measured.2.1.trans (by decide), diff.trans (by decide), len,
    ids.trans decisions.2.2.2, h.result.trimmed.read.trans eq, tail.trans (untouched v 0 1 (-1) 345 (by decide))⟩

#print axioms threshold_placed
#print axioms equal_cap_placed
#print axioms overflow_placed
#print axioms negative_placed

end Test

end CVPRelease.CleanJoint
