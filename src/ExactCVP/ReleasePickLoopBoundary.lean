import ExactCVP.ReleasePickLoopWords

/-! # Boundary runs with exact outcomes and path lengths -/

namespace CVPRelease.PickLoop

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open CVP.Parameters (ell)
open PickScan
open ExpLoop (Exact)

variable {m n i j H : ℕ} {a : Fin m → Fraction} {d : Arrays} {p : Fraction}
  {W : Window} {u v : Memory} {xs : Fin m → ℚ} {s : ℚ}

/-- No readable elements, one candidate, and an arbitrary represented
variance. Neither stride nor base has to satisfy a separation inequality. -/
theorem empty_exact (hs : Represents p s) (src : Source Fin.elim0 d p 1 u) :
    Exact (searchWindow Fin.elim0 d p 1) text u 76 writes (fun v =>
      WordsAt v 50 [1,0,0,0,16777216] ∧ v 44 = 1 ∧ v 45 = 1 ∧ v 206 = 2 ∧
      Source Fin.elim0 d p 1 v) := by
  have sep : Apart d 0 writes := ⟨fun r => r.elim0, fun r => r.elim0⟩
  obtain ⟨v, path, h, fr, wr⟩ := exact_run (tight ..) (by decide) sep
    (xs := Fin.elim0) (fun r => r.elim0) hs src
  obtain ⟨words, dy, log, count, _⟩ := h.words
  exact ⟨v, path, ⟨words, log, count, dy, h.source⟩, fr, wr⟩

def unitScale : Fraction := ⟨9,9⟩

theorem unit_exact : Represents unitScale 1 := by constructor <;> norm_num [unitScale]

/-- The first candidate attains the largest possible gap. The sentinel
must be strictly greater, and m may exceed the original rank. -/
theorem full_gap (sep : Apart d 2 writes)
    (src : Source (fun _ : Fin 2 => ⟨600000,2⟩) d unitScale 1 u) :
    Exact (searchWindow (fun _ : Fin 2 => ⟨600000,2⟩) d unitScale 1) text u 121 writes
      (fun v => WordsAt v 50 [1,0,2,2,16777216]) := by
  have hx : ∀ _ : Fin 2, Represents ⟨600000,2⟩ 300000 := by
    intro r
    constructor <;> norm_num
  obtain ⟨v, path, h, fr, wr⟩ := exact_run (tight ..) (by decide) sep hx unit_exact src
  have f : fuel (fun _ : Fin 2 => 300000) 1 1 = 121 := by decide
  have val : resultWords (fun _ : Fin 2 => 300000) 1 1 = [1,0,2,2,16777216] := by decide
  rw [f] at path wr
  exact ⟨v, path, val ▸ h.words.1, fr, wr⟩

/-- Equal zero gaps with different cuts. A non-strict replacement would
change both cuts and the power. -/
def jumpData (_ : Fin 1) : ℚ := 1180591620717411303424

def jumpWords (_ : Fin 1) : Fraction := ⟨2361183241434822606848,2⟩

theorem jump_exact (r : Fin 1) : Represents (jumpWords r) (jumpData r) := by
  constructor <;> norm_num [jumpWords, jumpData]

theorem tie_check :
    Pick.count 2 = 8 ∧ (Pick.lowerCut jumpData 1 2 1).val = 0 ∧
    (Pick.upperCut jumpData 1 2 1).val = 0 ∧ (Pick.lowerCut jumpData 1 2 2).val = 1 ∧
    (Pick.upperCut jumpData 1 2 2).val = 1 ∧ Pick.choose jumpData 1 2 = 1 ∧
    resultWords jumpData 1 2 = [1,0,0,0,281474976710656] := by decide

theorem tie_run (sep : Apart d 1 writes) (src : Source jumpWords d unitScale 2 u) :
    Runs (searchWindow jumpWords d unitScale 2) text u (ticks 1 2) writes
      (fun v => WordsAt v 50 [1,0,0,0,281474976710656] ∧ v 207 = (power 2 8 : ℤ)) := by
  apply (intrinsic (by decide) sep jump_exact unit_exact src).result
  intro v _ h
  have eq := tie_check.2.2.2.2.2.2
  exact ⟨eq ▸ h.words.1, h.final.pow⟩

/-- In the rank-two test the only zero gap occurs at the eighth and
last candidate. The seven entries occupy the preceding seven windows. -/
def staircase (r : Fin 7) : ℚ := (power 2 (r.val+1) : ℚ)
def staircaseWords (r : Fin 7) : Fraction := ⟨↑(power 2 (r.val+1)),1⟩

private theorem nat_exact (k : ℕ) : Represents ⟨↑k,1⟩ (k : ℚ) := by
  constructor <;> simp

theorem staircase_exact (r : Fin 7) : Represents (staircaseWords r) (staircase r) :=
  nat_exact (power 2 (r.val+1))

theorem last_check :
    Pick.choose staircase 1 2 = 8 ∧ resultWords staircase 1 2 = [8,7,7,0,↑(power 2 8)] := by
  decide

theorem last_run (sep : Apart d 7 writes) (src : Source staircaseWords d unitScale 2 u) :
    Runs (searchWindow staircaseWords d unitScale 2) text u (ticks 7 2) writes
      (fun v => WordsAt v 50 [8,7,7,0,↑(power 2 8)]) := by
  apply (intrinsic (by decide) sep staircase_exact unit_exact src).result
  intro v _ h
  rw [← last_check.2]
  exact h.words.1

#print axioms empty_exact
#print axioms full_gap
#print axioms tie_run
#print axioms last_run

end CVPRelease.PickLoop
