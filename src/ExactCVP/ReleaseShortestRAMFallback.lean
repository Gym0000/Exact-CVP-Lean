import ExactCVP.ReleaseShortestRAMBoundary

/-! Boundaries where the physical winner comes from the identity buffer. -/

namespace CVPRelease.ShortestRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun Observed Log loopLog)
open ScoreRAM

open SVPBoost (Tape)
open Spec (Basis)
open RationalChart

namespace Boundary

def singleQ : Basis 1 1 := fun _ _ => Exact.integer (-3)
def singleX : IntTable 1 1 := fun _ _ => -15

theorem single_clear : Cleared singleQ singleX 5 := by
  refine ⟨by norm_num, fun _ _ => ?_⟩
  norm_num [singleX,singleQ,Exact.integer_eq]

theorem single_full : LinearIndependent ℚ singleQ.col := by
  apply (SVPBoost.ranked_iff singleQ).mp
  intro i
  fin_cases i
  decide

/-- The zero-iteration scan still runs its exit test. Registers 215 and 53,
the identity and the score cell may have unrelated incoming values. -/
noncomputable def tiny (s : LinftySVP.Algorithm.Memory) : LinftySVP.Algorithm.Memory :=
  let h := (((s.update 210 1).update 211 1).update 212 258).update 213 259
  let b := ((h.update 214 260).update 216 261).update 126 0
  (b.update 258 (-15)).update 259 0

theorem tiny_input (s : LinftySVP.Algorithm.Memory) : Input 258 259 260 261 singleX [] (tiny s) := by
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,fun i => Fin.elim0 i⟩
  all_goals try intro i
  all_goals try intro j
  all_goals simp [tiny,Finsupp.update_apply,singleX,Fin.eq_zero]

theorem tiny_layout : Buffers (window 262 4 1 1) 258 259 260 261 1 1 0 :=
  ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      apart_disjoint (.inl (by decide)), apart_disjoint (.inl (by decide)),
      apart_disjoint (.inl (by decide))⟩,apart_disjoint (.inl (by decide)),
      apart_disjoint (.inl (by decide))⟩

theorem empty (s : LinftySVP.Algorithm.Memory) :
    Runs (window 262 4 1 1) text (tiny s) 75 (writes 260 261 1 0) (fun y =>
      y 33 = 0 ∧ y 220 = 225 ∧ y 50 = 1 ∧ y 53 = 260 ∧
      y 260 = 1 ∧ y 261 = 225 ∧ y 215 = 1 ∧ y 126 = 0 ∧ y 262 = s 262) := by
  have width : measured (tiny s) 258 259 260 1 1 0 ≤ 4 := by
    rw [measured_le]
    refine ⟨by decide, ?_, ?_, fun _ h => by omega⟩
    all_goals
      intro i hi
      have eq : i = 0 := by omega
      simp [eq,tiny,Finsupp.update_apply]
      decide
  obtain ⟨y,path,res⟩ := exact_result (by decide) single_clear single_full (tiny_input s)
    tiny_layout width (window_fits ..)
  have key : scores singleX 0 (rows []) (0 : Fin 1) = 225 := by
    have unit : rows (n := 1) [] 0 = SVPBoost.unit 0 := rows_start [] (n := 1) (by decide)
    rw [scores,unit]
    norm_num [score, square, dot, singleX, SVPBoost.unit]
  have eq : chosen singleX (by decide) [] = (0 : Fin 1) := Fin.ext (by simp)
  have val := res.value
  have ptr := res.ptr
  have idx := res.index
  rw [eq] at idx ptr val
  rw [key] at val
  apply path.runs
  refine ⟨idx,val,res.rank,ptr,res.input.zs 0 0,(res.cache 0).trans key,
    res.input.args.count,res.trialCount,?_⟩
  rw [path.frame 262 (by rw [mem_writes]; decide)]
  simp [tiny,Finsupp.update_apply]

/-- Here the first column loses to the second and no reply can change
the winner. The score output is before the coefficient table. -/
def reversedX : IntTable 2 2 := ![![-4,0], ![0,1]]
def misses : Tape 2 := [none, some 0, none]

theorem missed_scores : scores reversedX 0 (rows misses) = (![16,1,0,0,0] : Fin 5 → ℤ) := by
  have eq : rows misses = (![![1,0],![0,1],![0,0],![0,0],![0,0]] : IntTable 5 2) := by
    funext i j
    change Fin 5 at i
    fin_cases i <;> fin_cases j <;> rfl
  rw [eq]
  funext i
  change Fin 5 at i
  fin_cases i <;> norm_num [scores,score,square,dot,Fin.sum_univ_two,reversedX]

theorem all_missed {s : LinftySVP.Algorithm.Memory} {w : ℕ} (h : Input 258 262 269 264 reversedX misses s)
    (hw : measured s 258 262 269 2 2 3 ≤ w) :
    Runs (window 279 w 2 2) text s 548 (writes 269 264 2 3) (fun y =>
      y 33 = 1 ∧ y 220 = 1 ∧ y 53 = 271 ∧ y 271 = 0 ∧ y 272 = 1 ∧
      y 264 = 16 ∧ y 265 = 1 ∧ y 266 = 0 ∧ y 267 = 0 ∧ y 268 = 0) := by
  have lay : Buffers (window 279 w 2 2) 258 262 269 264 2 2 misses.length := by
    refine ⟨⟨by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_,
      apart_disjoint (.inl (by decide)), apart_disjoint (.inl (by decide)),
      apart_disjoint (.inr (by decide))⟩,apart_disjoint (.inl (by decide)),
      apart_disjoint (.inl (by decide))⟩
    all_goals change _ ≤ 279; decide
  obtain ⟨_,path,pub⟩ := physical_exact (by decide) h lay hw (window_fits ..)
  have eq : chosen reversedX (by decide) misses = (1 : Fin 5) := by
    unfold chosen
    rw [missed_scores]
    change leader (![16,1,0,0,0] : Fin 5 → ℤ) (by decide) 5 = 1
    decide
  have vals := pub.cache
  have val := pub.value
  have ptr := pub.ptr
  have idx := pub.index
  rw [eq] at idx ptr val
  rw [missed_scores] at vals val
  exact path.runs ⟨idx,val,ptr,pub.input.zs 1 0,pub.input.zs 1 1,
    vals 0,vals 1,vals 2,vals 3,vals 4⟩

theorem unit_tie : leader (![9,9,0,9] : Fin 4 → ℤ) (by decide) 4 = 0 := by decide

#print axioms empty
#print axioms all_missed
#print axioms unit_tie

end Boundary

end CVPRelease.ShortestRAM
