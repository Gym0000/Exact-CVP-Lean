import ExactCVP.ReleaseDirectPickSpace

/-! # Boundary executions from dirty low memory -/

namespace CVPRelease.DirectPick

open LinftySVP.Algorithm (Memory Program State bits addressBits run)
open LinftySVP.Algorithm.Structured (SameOutside At fragment fragment_length fragment_seq)
open RSA.Machine.Primitives (coinFree)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Edge (Fits TableAt RowAt ExactRun)
open ScoreRAM (clearedX clearedV)

namespace Test

open SparsePairs.Test (A target cleared)

/-- Here the target precedes the list and the matrix comes last. The three
minimizing occurrences have IDs 1, 2 and 5, of which 1 and 5 coincide. -/
def site : Site := ⟨267,273,265,275⟩
def sample : List (Coeff 1) := [![-2],![1],![0],![-1],![2],![1]]

noncomputable def init (s : Memory) (D : Site) (u m n : ℕ) :=
  let a := ((s.update 41 u).update 218 D.rows).update 248 D.free
  (((a.update 165 m).update 166 n).update 167 D.matrix).update 168 D.target

theorem args (s : Memory) (D : Site) (u m n : ℕ) : Args D m n u (init s D u m n) := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_⟩ <;> simp [init,Finsupp.update_apply]

theorem init_high (s : Memory) (D : Site) (u m n i : ℕ) (hi : 257 ≤ i) :
    init s D u m n i = s i := by
  simp [init,Finsupp.update_apply,show i ≠ 41 by omega,show i ≠ 218 by omega,
    show i ≠ 248 by omega,show i ≠ 165 by omega,show i ≠ 166 by omega,
    show i ≠ 167 by omega,show i ≠ 168 by omega]

noncomputable def payload (s : Memory) :=
  let a := (((s.update 265 4).update 266 (-8)).update 267 (-2)).update 268 1
  let b := (((a.update 269 0).update 270 (-1)).update 271 2).update 272 1
  ((b.update 273 8).update 274 (-16)).filter (fun i => i < 275)

noncomputable def entry (s : Memory) := init (payload s) site 6 2 1

theorem resident (s : Memory) : Input site A target sample (entry s) := by
  refine ⟨by constructor <;> decide,args ..,?_,?_,?_,?_⟩
  · intro i j
    change Fin 6 at i
    fin_cases i <;> fin_cases j <;> rw [entry,init_high _ _ _ _ _ _ (by decide)] <;>
      simp [payload,site,Finsupp.update_apply,sample]
  · rw [cleared.1]
    intro i j
    fin_cases i <;> fin_cases j <;> rw [entry,init_high _ _ _ _ _ _ (by decide)] <;>
      simp [payload,site,Finsupp.update_apply]
  · rw [cleared.2]
    intro i
    fin_cases i <;> rw [entry,init_high _ _ _ _ _ _ (by decide)] <;>
      simp [payload,site,Finsupp.update_apply]
  · intro i hi
    change 275 ≤ i at hi
    rw [entry,init_high _ _ _ _ _ _ (by omega)]
    simp [payload,Nat.not_lt.mpr hi]

theorem distances : ScoreRAM.scores (clearedX A target) (clearedV A target)
    (SparsePairs.rows sample.get ([0] : List (Coeff 1)).get 0) = ![2000,80,80,720,720,80] := by
  have rows : SparsePairs.rows sample.get ([0] : List (Coeff 1)).get 0 =
      ![![-2],![1],![0],![-1],![2],![1]] := by
    funext i j
    change Fin 6 at i
    fin_cases i <;> fin_cases j <;> decide
  rw [cleared.1,cleared.2,rows]
  funext i
  change Fin 6 at i
  fin_cases i <;> norm_num [ScoreRAM.scores,ScoreRAM.score,ScoreRAM.square,ScoreRAM.dot,
    Fin.sum_univ_two,Fin.sum_univ_one]

/-- Nonzero placement, arbitrary counters, junk scratch and continuation. -/
theorem signed_tie (s : Memory) (time peak : ℕ) (rest : Program) :
    let H := List.replicate 17 FasterSVP.RAM.Instr.halt ++ (program 17 ++ rest)
    let a : State := ⟨17,entry s,false,time,peak⟩
    ∃ z, run H 664 a = PMF.pure z ∧ z.pc = 162 ∧ z.halted = false ∧
      z.time ≤ time + price site 6 2 1 (dataWidth site 2 1 6 (entry s)) 17 ∧
      z.mem 215 = 6 ∧ z.mem 217 = 288 ∧ z.mem 225 = 289 ∧
      z.mem 33 = 1 ∧ z.mem 220 = 80 ∧ z.mem 50 = 277 ∧ z.mem 288 = 1 ∧
      z.mem 275 = 0 ∧ z.mem 257 = s 257 ∧ z.mem 199 = s 199 ∧ Guest.Clean 289 z.mem := by
  intro H a
  have loc : At H a.pc (program a.pc) := by
    intro i hi
    unfold H
    rw [List.getElem?_append_right (by rw [List.length_replicate]; change 17 ≤ 17+i; omega),
      List.length_replicate,show a.pc+i-17 = i from Nat.add_sub_cancel_left 17 i,
      List.getElem?_append_left hi]
  obtain ⟨z,r⟩ := execute (s:=a) (resident s) rfl loc
  obtain ⟨_,scan⟩ := r.phases
  obtain ⟨i,win,idx,minimum,ptr,copy⟩ := scan.result.integer.scan.winner (by decide)
  rw [distances] at win minimum
  rw [SparsePairs.Test.first win] at idx minimum ptr copy
  have keep := r.frame
  refine ⟨z,r.paid.run_eq,r.paid.next,r.paid.live,r.time,r.result.count,r.result.winner,
    r.result.next,idx,minimum,ptr,copy 0,?_,?_,?_,keep.tail⟩
  · exact (keep.before 275 (by decide) (by decide)).trans ((resident s).tail 275 le_rfl)
  · rw [keep.gap]
    simp [a,entry,init,payload,Finsupp.update_apply]
  · rw [keep.bank 199 (by decide) (by decide)]
    simp [a,entry,init,payload,Finsupp.update_apply]

def bottom : Site := ⟨265,265,265,265⟩
noncomputable def blank (s : Memory) (u n : ℕ) :=
  init (s.filter (fun i => i < 265)) bottom u 0 n

theorem blank_clean (s : Memory) (u n : ℕ) : Guest.Clean 265 (blank s u n) := by
  intro i hi
  rw [blank,init_high _ _ _ _ _ _ (by omega)]
  simp [Nat.not_lt.mpr hi]

/-- Two zero output coordinates are physically written on an empty list.
The shared row at 265 remains untouched. -/
theorem empty (s : Memory) :
    Runs (arena bottom (0 : Basis 0 2) 0 0 0) text (blank s 0 2) 54 (writes bottom 0 2)
      (fun b => b 215 = 0 ∧ b 33 = 0 ∧ b 220 = 0 ∧ b 217 = 267 ∧ b 225 = 269 ∧
        b 265 = 0 ∧ b 266 = 0 ∧ b 267 = 0 ∧ b 268 = 0 ∧ Guest.Clean 269 b) := by
  have input : Input bottom (0 : Basis 0 2) 0 [] (blank s 0 2) :=
    ⟨by constructor <;> decide,args ..,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
      fun i => Fin.elim0 i,blank_clean s 0 2⟩
  obtain ⟨_,path,r⟩ := exact_run (w:=0) input (by simp)
  obtain ⟨row,id,score⟩ := r.empty rfl
  rw [r.winner,Int.toNat_natCast] at row
  have keep := protect input path.frame
  apply path.runs
  exact ⟨r.count,id,score,r.winner,r.next,
    (keep.before _ (by decide) (by decide)).trans (input.tail _ le_rfl),
    (keep.before _ (by decide) (by decide)).trans (input.tail _ (by decide)),row 0,row 1,keep.tail⟩

/-- With no coordinates and no ambient dimensions, three occurrences
still cause three scores to be written. The answer base equals the frontier. -/
theorem zero_stride (s : Memory) :
    Runs (arena bottom (0 : Basis 0 0) 0 0 3) text (blank s 3 0) (ticks 3 0 0)
      (writes bottom 3 0) (fun b => b 215 = 3 ∧ b 33 = 0 ∧ b 217 = 268 ∧ b 225 = 268 ∧
        b 265 = 0 ∧ b 266 = 0 ∧ b 267 = 0 ∧ Guest.Clean 268 b) := by
  have input : Input bottom (0 : Basis 0 0) 0 [0,0,0] (blank s 3 0) :=
    ⟨by constructor <;> decide,args ..,fun _ j => Fin.elim0 j,fun i => Fin.elim0 i,
     fun i => Fin.elim0 i,blank_clean s 3 0⟩
  obtain ⟨_,path,r⟩ := exact_run (w:=0) input (fun _ _ j => Fin.elim0 j)
  obtain ⟨i,idx,_,_,_,_,best⟩ := r.first (by decide)
  have equal : CleanList.choose (0 : Basis 0 0) 0 [0,0,0] = 0 := Subsingleton.elim _ _
  have le := (best 0 0 rfl).2 (by rw [equal])
  rw [Nat.eq_zero_of_le_zero le] at idx
  have keys := r.keys
  have score (c : Coeff 0) : CVPBase.Distance.key (0 : Basis 0 0) 0 c = 0 := by
    simp [CVPBase.Distance.key]
  simp only [List.map_cons,List.map_nil,score] at keys
  apply path.runs
  exact ⟨r.count,idx,r.winner,r.next,wordsAt_get keys 0 (by decide),
    wordsAt_get keys 1 (by decide),wordsAt_get keys 2 (by decide),(protect input path.frame).tail⟩

#print axioms resident
#print axioms signed_tie
#print axioms empty
#print axioms zero_stride

end Test
end CVPRelease.DirectPick
