import ExactCVP.ReleaseFlagMulRelocated
import ExactCVP.ReleaseFlagMulReuse

/-!
# A concrete pair of calls with a physical handoff

In this singleton test the original basis word doubles as a distinct
second right factor. The handoff moves all four pointers with machine
instructions and starts the second allocation at the first free word.
-/

namespace CVPRelease.FlagMul

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Layered.Main.Impl.ReduceBasis.Columns (addr Stored)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open GramCore (Data Column)
open Edge (FitsTable TableAt RowAt)
open PivotUse
local notation "Mem" => LinftySVP.Algorithm.Memory
local notation "widthOf" => LinftySVP.Algorithm.bits

namespace Boundary

def nextFactor : Tiny.Change 1 := fun _ _ => 7

def handoff : Ops :=
  [.const ⟨200,by decide⟩ 0,
   .add ⟨214,by decide⟩ ⟨212,by decide⟩ ⟨200,by decide⟩,
   .add ⟨212,by decide⟩ ⟨215,by decide⟩ ⟨200,by decide⟩,
   .add ⟨213,by decide⟩ ⟨216,by decide⟩ ⟨200,by decide⟩,
   .add ⟨215,by decide⟩ ⟨217,by decide⟩ ⟨200,by decide⟩]

def handoffWrites : Finset ℕ := {200,212,213,214,215}

def win : Window := window 263 1 1 6 5 3

theorem handoff_run (s : Mem) :
    Between win (block handoff) 5 handoffWrites 258 259 259 260 258 263 3 2 2
      column target factor factor nextFactor (singleton s) := by
  intro u _ first
  have base : u 212 = 258 := first.inputs.base
  have dst : u 215 = 260 := first.inputs.dst
  have ptr : u 216 = 262 := first.ptr
  have next : u 217 = 263 := first.next
  have safe : safeBlock win handoff u := by
    simp [handoff,safeBlock,safeOp,Named.Op.lower,bank,
      LinftySVP.Algorithm.Structured.Op.instruction,LinftySVP.Algorithm.Structured.Op.eval,
      memoryAddresses,operands,Finsupp.update_apply,base,dst,ptr,next]
    decide +kernel
  have wr : writesIn handoffWrites handoff u := by
    simp [handoff,handoffWrites,writesIn,Named.Op.lower,bank,
      LinftySVP.Algorithm.Structured.Op.writeAddress]
  apply Runs.block _ safe wr
  have prior : u 258 = 7 := first.inputs.packed.col 0 0
  have rows : u 210 = 1 := first.inputs.rows
  have cols : u 211 = 1 := first.inputs.cols
  refine ⟨?_,?_,?_,?_,?_,?_,?_,fun i lo _ => evalBlock_frame wr i
    (by simp [handoffWrites]; omega)⟩
  all_goals try intro i j; fin_cases i; fin_cases j
  all_goals simp [handoff,evalBlock,Named.Op.lower,bank,LinftySVP.Algorithm.Structured.Op.eval,
    Finsupp.update_apply,addr,nextFactor,base,dst,ptr,next,square,prior,rows,cols]

def pairText : Text := twiceText (block handoff)

theorem pair_coinFree : RSA.Machine.Primitives.coinFree (lowered pairText) = true :=
  twice_coinFree (by decide +kernel)

/-- Signed scalar 7 is first multiplied by -3, then by 7. The original
accumulator -3 goes through 9 to 63. The target remains -3 both times. -/
theorem two_calls (s : Mem) :
    Runs win pairText (singleton s) 261
      (writes 260 1 1 ∪ (handoffWrites ∪ writes 263 1 1)) (fun u =>
        u 216 = 265 ∧ u 217 = 266 ∧ u 263 = -147 ∧ u 264 = -3 ∧ u 265 = 63 ∧
        u 266 = s 266) := by
  have fit : FitsTable 3 nextFactor := fun _ _ => (by decide : widthOf 7 ≤ 3)
  have path := twice_run tight (by decide : 257 < 258) (by decide : 258+1*1 ≤ 263)
    le_rfl (W := win) le_rfl (singleton_input s) singleton_small singleton_fit singleton_fit fit
    (window_width 263 1 1 6 5 3) (handoff_run s)
  apply path.result
  intro u fr out
  obtain ⟨packed,stored,_,_,ptr,next⟩ := out
  have product : (factor * nextFactor) 0 0 = -21 := by
    rw [Matrix.mul_apply,Fin.sum_univ_one]
    decide
  have final : (factor * (factor * nextFactor)) 0 0 = 63 := by
    rw [Matrix.mul_apply,Fin.sum_univ_one,product]
    decide
  have col : GramRebase.multiply column (factor * nextFactor) 0 0 = -147 := by
    rw [GramRebase.multiply,GramCore.dot_eq,Fin.sum_univ_one,product]
    decide
  exact ⟨ptr,next,(packed.col 0 0).trans col,packed.target 0,(stored 0 0).trans final,
    (fr 266 (by simp only [Finset.mem_union,mem_writes]; decide)).trans
      (singleton_tail s 266 (by decide))⟩

#print axioms handoff
#print axioms pairText
#print axioms pair_coinFree
#print axioms handoff_run
#print axioms two_calls

end Boundary

end CVPRelease.FlagMul

