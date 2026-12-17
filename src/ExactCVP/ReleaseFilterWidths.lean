import ExactCVP.ReleaseRunArgs
import ExactCVP.ReleaseGridFilterTwice

/-! # Bounding the two grid scans from the original input -/
namespace CVPRelease.FilterWidths
open CVP.Parameters (Schedule Fits Cost HasRate hot cold)
open LinftySVP.Algorithm (Program State bits)
open Spec (Basis cvpBits)
open Greedy (replay Tapes)
open LinkRate (rank_rate length_rate const_rate scale_rate mul_zero_rate)
open GramRebase (stageWidth stage_rate cacheWidth cache_rate rawWidth cache current)
open GridFilter (fields fraction)

variable {m n L j : ℕ} {A : Basis m n} {t : Fin m → ℚ}
    {x : Tapes n} {ρ δ : ℝ} {c : Schedule}

def top (A : Basis m n) (t : Fin m → ℚ) (x : Tapes n) :=
  cache (Twice.inputDen A t) (current A t x n) (GramScale.rhs A t)

def grid (A : Basis m n) (x : Tapes n) := GridRAM.output (replay A x n).basis

def count (n L : ℕ) := GridRAM.count L n (stageWidth L)
def width (n L : ℕ) := cacheWidth L + L + GridRAM.wordBound L n (stageWidth L)

theorem count_rate : HasRate count 0 :=
  (MainPrice.last stage_rate).add (const_rate 1)
theorem width_rate : HasRate width 0 :=
  (cache_rate.add length_rate).add (MainPrice.word stage_rate)

theorem cache_bound (full : LinearIndependent ℚ A.col) (t : Fin m → ℚ) (x : Tapes n) :
    AdjCheck.cacheBits (top A t x) ≤ cacheWidth (cvpBits A t).length := by
  let X := current A t x n
  let y := GramScale.rhs A t
  let L := (cvpBits A t).length
  have rep := GramRebase.at_stage t x full n
  have ind := (Greedy.replay_represents A x full n).independent
  have basis := rep.independent ind
  have small := (GramRebase.stage_small t x full n).widen (UpdateRows.width_le L).2
  have hm : m ≤ L := (InputBounds.input full t).rows
  have hn : n ≤ L := (InputBounds.input full t).cols
  have hi := (GramRebase.bounded rep ind small hm hn).1
  apply AdjCheck.cacheBits_le.mpr
  refine ⟨fun i => hi i i,?_⟩
  intro i
  have prev := GramInteger.run_correct basis y i.isLt.le
  have last := GramInteger.run_correct basis y (le_refl n)
  have eq : GramInteger.scale X (GramCore.run X y n) i.val i.isLt.le =
      (GramCore.run X y i.val).denom :=
    Int.cast_injective (α := ℚ) ((last.scale_eq i.isLt.le).trans prev.denom.symm)
  change (GramInteger.scale X (GramCore.run X y n) i.val i.isLt.le).natAbs.size ≤ cacheWidth L
  rw [eq]
  apply (prev.denom_size small.1).trans
  refine le_trans (b:=GramInteger.storeBits L L (rawWidth L)) ?_ (by unfold cacheWidth;omega)
  rw [GramInteger.storeBits_eq,GramInteger.storeBits_eq];gcongr

theorem grid_bound (full : LinearIndependent ℚ A.col) (t : Fin m → ℚ) (x : Tapes n) :
    let L := (cvpBits A t).length
    (grid A x).length ≤ count n L ∧
    fields (top A t x) (grid A x) ≤ width n L := by
  intro L
  let B := (replay A x n).basis
  have hm : m ≤ L := (InputBounds.input full t).rows
  have den := (CacheRAM.wire_den A t).2
  have le := den.trans ((InputBounds.length_le_W _).trans (UpdateRows.width_le L).1)
  have reduce : Grid.entryBits B ≤ stageWidth L :=
    BasisGrid.entry_bound (GramRebase.at_stage t x full n) (GramRebase.stage_small t x full n) le
  constructor
  · rw [grid,GridRAM.output_length]
    change GridRAM.count m n (Grid.entryBits B) ≤ _
    simp only [count,GridRAM.count,GridRAM.last,Grid.steps,Grid.matrixHeight,Grid.height,Grid.denomBits]
    gcongr
  · have each (q : Grid.Width) (mem : q ∈ grid A x) :
        WindowStep.inputBits (top A t x) (fraction q) ≤ width n L := by
      have len := Grid.square_bits (n:=n) (u:=Grid.denomBits m n (Grid.entryBits B))
        (v:=m+Grid.entryBits B) mem
      have maxWidth : 2*Grid.storedBits n (Grid.matrixHeight m n (Grid.entryBits B)) ≤
          GridRAM.wordBound L n (stageWidth L) := by
        apply le_trans (b:=GridRAM.wordBound m n (Grid.entryBits B))
        · unfold GridRAM.wordBound;omega
        simp only [GridRAM.wordBound,GridRAM.count,GridRAM.last,Grid.steps,Grid.storedBits,
          Grid.matrixHeight,Grid.height,Grid.denomBits]
        gcongr
      have f₁ := len.1.trans maxWidth
      have f₂ := len.2.trans maxWidth
      have hd : bits (top A t x).denominator ≤ L := den
      have hc : AdjCheck.cacheBits (top A t x) ≤ cacheWidth L := cache_bound full t x
      simp only [WindowStep.inputBits,max_le_iff, fraction,Setup.bits_nat,width]
      exact ⟨hc.trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..)),
        hd.trans ((Nat.le_add_left ..).trans (Nat.le_add_right ..)),
        f₁.trans (Nat.le_add_left ..),f₂.trans (Nat.le_add_left ..)⟩
    generalize grid A x = qs at *
    induction qs with
    | nil => exact Nat.zero_le _
    | cons q qs ih =>
      exact max_le (each q List.mem_cons_self) (ih fun y hy => each y (List.mem_cons_of_mem _ hy))

#print axioms count_rate
#print axioms width_rate
#print axioms cache_bound
#print axioms grid_bound
end CVPRelease.FilterWidths
