import ExactCVP.ReleaseCorrFuelPlaced

/-! # Physical selection from a generated GridRAM table

The caller leaves GridRAM's output descriptor in 212 and supplies a
zero-based index in 135. The selection uses two indirect loads.
-/

namespace CVPRelease.CorrFuel

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add Instr)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis)
open scoped RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

open GridRAM (PairAt)
open Chunks (indirect blockLog)

variable {W : Window} {s : Memory} {m n p a i x y : ℕ} {A : Basis m n}

def pick : Ops :=
  [.add r[22] r[135] r[135], .add r[22] r[212] r[22], .const r[23] 1,
   .add r[23] r[22] r[23], .load r[20] r[22], .load r[21] r[23]]

def pickLog (a i x y : ℕ) : Edge.Log :=
  [none, none, none, none, some (.read (a+2*i) x), some (.read (a+2*i+1) y)]

/-- Both effective addresses and the values actually fetched there. -/
theorem pick_observed (high : 257 < a) (base : s 212 = (a:ℤ)) (index : s 135 = (i:ℤ))
    (pair : PairAt s (a+2*i) (x,y)) : Edge.Observed (block pick) s (pickLog a i x y) := by
  have ea : ((a:ℤ)+(i+i)).toNat = a+2*i := by omega
  have eb : ((a:ℤ)+(i+i)+1).toNat = a+2*i+1 := by omega
  have h₁ : a+2*i ≠ 22 := by omega
  have h₂ : a+2*i ≠ 23 := by omega
  have h₃ : a+2*i+1 ≠ 20 := by omega
  have h₄ : a+2*i+1 ≠ 22 := by omega
  have h₅ : a+2*i+1 ≠ 23 := by omega
  apply Edge.Observed.ops _ (by simp [pick, Named.Op.lower])
  simp [pick, pickLog, blockLog, Named.Op.lower, instruction, eval, indirect,
    Finsupp.update_apply, base, index, ea, eb, h₁, h₂, h₃, h₄, h₅, pair.1, pair.2]

theorem pick_run (high : 257 < a) (top : a+2*i+1 < W.hi)
    (base : s 212 = (a:ℤ)) (index : s 135 = (i:ℤ)) (pair : PairAt s (a+2*i) (x,y))
    (wx : x.size ≤ (W.env 0).width) (wy : y.size ≤ (W.env 0).width) :
    Runs W (block pick) s 6 bankWrites (fun u => u 20 = (x:ℤ) ∧ u 21 = (y:ℤ)) := by
  have wa : addressBits a ≤ (W.env 0).width := address_word (by omega)
  have wi : addressBits i ≤ (W.env 0).width := address_word (by omega)
  have one : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have w₂ : bits ((i:ℤ)+i) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]; exact address_word (by omega)
  have w₃ : bits ((a:ℤ)+(i+i)) ≤ (W.env 0).width := by
    rw [← Nat.cast_add, ← Nat.cast_add]; exact address_word (by omega)
  have w₄ : bits ((a:ℤ)+(i+i)+1) ≤ (W.env 0).width := by
    rw [← Nat.cast_add, ← Nat.cast_add, ← Int.natCast_succ]; exact address_word (by omega)
  have ea : ((a:ℤ)+(i+i)).toNat = a+2*i := by omega
  have eb : ((a:ℤ)+(i+i)+1).toNat = a+2*i+1 := by omega
  have h₁ : a+2*i ≠ 22 := by omega
  have h₂ : a+2*i ≠ 23 := by omega
  have h₃ : a+2*i+1 ≠ 20 := by omega
  have h₄ : a+2*i+1 ≠ 22 := by omega
  have h₅ : a+2*i+1 ≠ 23 := by omega
  change addressBits x ≤ _ at wx
  change addressBits y ≤ _ at wy
  refine Runs.block pick ?_ ?_ ?_
  · simp [pick, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, base, index, ea, eb, h₁, h₂, h₃, h₄, h₅,
      pair.1, pair.2, wa, wi, w₂, w₃, w₄, wx, wy]
    omega
  · simp [pick, writesIn, Named.Op.lower, writeAddress, mem_bank]
  · simp [pick, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, base, index,
      ea, eb, h₁, h₂, h₃, h₄, h₅, pair.1, pair.2]

/-- The selected square as it appears in the rational solver. -/
def selected (A : Basis m n) (i : ℕ) :=
  GridSolve.decode (GridRAM.term m n (Grid.entryBits A) i)

theorem selected_eq (A : Basis m n) (hi : i < (GridRAM.output A).length) :
    (GridSolve.widths A)[i]'(by change i < ((GridRAM.output A).map GridSolve.decode).length
                                rwa [List.length_map]) = selected A i := by
  change ((GridRAM.output A).map GridSolve.decode)[i]'(by rwa [List.length_map]) = selected A i
  rw [List.getElem_map, GridRAM.output_at A hi]
  rfl

theorem selected_pair (grid : GridRAM.Result A (p+2) a s)
    (hi : i < (GridRAM.output A).length) :
    let t := GridRAM.term m n (Grid.entryBits A) i
    PairAt s (a+2*i) t ∧ 0 < t.1 ∧ 0 < t.2 ∧
    (t.1:ℚ) / t.2 = selected A i ∧ GridRAM.pairValue s a i = selected A i := by
  intro t
  have pair : PairAt s (a+2*i) t := by
    rw [show t = (GridRAM.output A)[i] from (GridRAM.output_at A hi).symm]
    exact grid.at_index hi
  have pos := grid.positive hi
  rw [pair.1, pair.2, Int.natCast_pos, Int.natCast_pos] at pos
  refine ⟨pair,pos.1,pos.2,(GridSolve.decode_eq t).symm,?_⟩
  rw [GridRAM.pairValue, pair.1, pair.2, Int.cast_natCast, Int.cast_natCast]
  exact (GridSolve.decode_eq t).symm

#print axioms pick
#print axioms pick_observed
#print axioms pick_run
#print axioms selected_pair

end CVPRelease.CorrFuel
