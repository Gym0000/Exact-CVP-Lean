import ExactCVP.ReleaseFlagMulBoundary

/-!
# Tight singleton placement and tail preservation

The final target word is also both one-by-one square inputs. All three
sources end at d. The singleton call starts inside a larger program
and returns to its caller's continuation.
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

open LinftySVP.Algorithm renaming State → RamState, Program → Prog, run → ramRun
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

namespace Boundary

def column : Data 1 1 := fun _ _ => 7
def target : Column 1 := fun _ => -3
def factor : Tiny.Change 1 := fun _ _ => -3

noncomputable def singleton (s : Mem) : Mem :=
  let h := (((s.update 210 1).update 211 1).update 212 258).update 213 259
  let p := (h.update 214 259).update 215 260
  (p.update 258 7).update 259 (-3)

theorem tight : Layout 258 259 259 260 1 1 := by constructor <;> decide

theorem singleton_input (s : Mem) :
    Input 258 259 259 260 column target factor factor (singleton s) := by
  refine ⟨⟨?_,?_,?_,?_,?_,GramRAM.packed_iff.mpr ⟨?_,?_⟩,?_⟩,?_,?_⟩
  all_goals try first | (intro i j; fin_cases i; fin_cases j) | (intro i; fin_cases i)
  all_goals simp [singleton,Finsupp.update_apply,addr,column,target,factor]

theorem singleton_small : GramRAM.Small 3 column target := by
  constructor
  · intro i j
    exact (by decide : widthOf 7 ≤ 3)
  · intro i
    exact (by decide : widthOf (-3) ≤ 3)

theorem singleton_fit : FitsTable 2 factor := fun _ _ => (by decide : widthOf (-3) ≤ 2)

theorem singleton_tail (s : Mem) (i : ℕ) (hi : 260 ≤ i) : singleton s i = s i := by
  simp (disch := omega) [singleton,Finsupp.update_apply,ite_eq_right]

theorem singleton_output {s u : Mem}
    (h : Result 258 259 259 260 3 2 2 column target factor factor s u) :
    u 216 = 262 ∧ u 217 = 263 ∧ u 260 = -21 ∧ u 261 = -3 ∧ u 262 = 9 := by
  have prod : (factor * factor) 0 0 = 9 := by
    rw [Matrix.mul_apply,Fin.sum_univ_one]
    decide
  exact ⟨h.ptr,h.next,(h.packed.col 0 0).trans (by decide +kernel),
    h.packed.target 0,(h.stored 0 0).trans prod⟩

/-- Arbitrary incoming time, peak, old memory and continuation. Even a dirty
frontier word survives unchanged, and a clean tail is clean on return. -/
theorem relocated (s : Mem) (time peak : ℕ) (rest : Prog) :
    let P := List.replicate 37 (.halt : LinftySVP.Algorithm.Instr) ++ (program 37 ++ rest)
    let r : RamState := ⟨37,singleton s,false,time,peak⟩
    ∃ z k, ramRun P k r = PMF.pure z ∧ k ≤ 128 ∧ z.pc = 157 ∧ z.halted = false ∧
      z.time ≤ time + cost 1 1 3 2 2 (Nat.size 260) r.pc.size ∧
      z.mem 216 = 262 ∧ z.mem 217 = 263 ∧
      z.mem 260 = -21 ∧ z.mem 261 = -3 ∧ z.mem 262 = 9 ∧
      z.mem 263 = s 263 ∧ (Guest.Clean 260 s → Guest.Clean 263 z.mem) ∧
      (∀ j, ramRun P (k+j) r = ramRun P j z) := by
  intro P r
  have here : At P 37 (program 37) := (At.self P).right.left
  obtain ⟨z,k,ret,pc,clock,_,resume⟩ := release (r := r) tight (singleton_input s)
    singleton_small singleton_fit singleton_fit rfl here
  have out := ret.placed.result
  obtain ⟨ptr,next,col,last,prod⟩ := singleton_output out
  refine ⟨z,k,ret.actual,ret.bound,pc,ret.placed.live,clock,ptr,next,col,last,prod,
    (out.kept.above 263 le_rfl).trans (singleton_tail s _ (by decide)),?_,resume⟩
  intro clean
  exact out.clean fun i hi => (singleton_tail s i hi).trans (clean i hi)

/-- Every source, target, and accumulator entry is zero, so a zero width
bound suffices despite unbounded prior contents of the work registers. -/
theorem zero_words (s : Mem)
    (h : Input 258 259 259 260 (0 : Data 1 1) 0 0 0 s) :
    Runs (window 260 1 1 0 0 0) text s 128 (writes 260 1 1)
      (fun u => u 260 = 0 ∧ u 261 = 0 ∧ u 262 = 0 ∧ u 217 = 263) := by
  have hx : GramRAM.Small 0 (0 : Data 1 1) 0 :=
    ⟨fun _ _ => Nat.le_refl 0, fun _ => Nat.le_refl 0⟩
  have hv : FitsTable 0 (0 : Tiny.Change 1) := fun _ _ => Nat.le_refl 0
  apply (execute tight h hx hv hv).result
  intro u _ out
  have prod := out.stored
  rw [zero_mul] at prod
  exact ⟨(out.packed.col 0 0).trans (by decide +kernel),out.packed.target 0,prod 0 0,out.next⟩

#print axioms singleton_output
#print axioms relocated
#print axioms zero_words

end Boundary

end CVPRelease.FlagMul

