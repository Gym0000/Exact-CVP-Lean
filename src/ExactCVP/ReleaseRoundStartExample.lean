import ExactCVP.ReleaseRoundStartBoundary

/-! # A nonempty table-first execution, including the duplicate hot trial -/
namespace CVPRelease.RoundStart

open LinftySVP.Algorithm (Memory State Program run WellFormed bits)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff cvpBits)
open CVP.Parameters (Schedule Cost Fits HasRate)
open Greedy (Tapes replay)

namespace Boundary

open ColdCache.Boundary (current target oldCache independent old_incompatible
  expected_columns expected_chart)
open LinftySVP.Algorithm (Instr)
open TurnTable (direct trial fallback)

/-- An arbitrary old signed link and an incompatible chart coexist with
the actual 57-instruction table and the whole 247-instruction prologue.
The output table starts at 294, the packed columns at 306 and the new
chart at 324. The word at 286 in the gap between the sources survives. -/
theorem relocated (dirty : Memory) (clean : Guest.Clean 290 dirty)
    (time peak : ℕ) (rest : Program) :
    let P := List.replicate 512 (.halt : Instr) ++
      (TrialTable.program 512 ++ (program 569 ++ rest))
    ∃ u y z, let s : State := ⟨512,u,false,time,peak⟩
      run P 79 s = PMF.pure y ∧ TurnTable.Result 290 1 292 1 2 294 y.mem ∧
      y.pc = 569 ∧ y.mem 257 = dirty 257 ∧ y.mem 212 = 306 ∧
      run P 930 y = PMF.pure z ∧ run P 1009 s = PMF.pure z ∧
      z.pc = 816 ∧ z.halted = false ∧ z.mem 257 = 0 ∧ z.mem 286 = dirty 286 ∧
      z.mem 150 = 294 ∧ z.mem 151 = 4 ∧
      TurnTable.read z.mem = [direct 290 0,fallback,trial 290 292 0 0,trial 290 292 0 0] ∧
      WordsAt z.mem 290 [1,2,2,3] ∧
      WordsAt z.mem 294 [1,290,0,0,0,0,2,290,292,2,290,292] ∧
      z.mem 165 = 3 ∧ z.mem 166 = 2 ∧ z.mem 167 = 280 ∧ z.mem 168 = 287 ∧
      CacheRAM.Materialized 265 oldCache z.mem ∧
      ¬ CacheRAM.Materialized 265 (LevelReuse.prepare current target) z.mem ∧
      z.mem 220 = 6 ∧ z.mem 226 = 306 ∧ z.mem 227 = 324 ∧ z.mem 212 = 335 ∧
      WordsAt z.mem 306 [3,6,0,-6,6,6,-2,12,-6] ∧
      WordsAt z.mem 324 [45,18,0,4536,66,972,45,4536,1,45,6] ∧
      Guest.Clean 335 z.mem ∧ DenomRAM.Billed P y z 930 ∧
      ∀ k, run P (1009+k) s = run P k z := by
  intro P
  obtain ⟨u,h,args,grid,raw,link,gap⟩ := fixture dirty clean
  let s : State := ⟨512,u,false,time,peak⟩
  have first : At P 512 (TrialTable.program 512) := by
    simpa only [List.length_replicate,Nat.zero_add] using (At.self P).right.left
  have last : At P 569 (program 569) := by
    simpa only [List.length_replicate,Nat.zero_add,TrialTable.program_length] using
      (At.self P).right.right.left
  obtain ⟨y,tab,law,pc,live,_,resume⟩ := TurnTable.placed_run (x := s)
    (by decide : 258 ≤ 294) args h.cursor rfl first
  have stay := TurnTable.preserved (by decide : 258 ≤ 294) tab.path.frame
  have ent : ColdCache.Input 280 287 306 current target y.mem :=
    shift h (fun i lo hi => stay.saved i (by omega))
      (fun i lo hi => stay.earlier i (by omega) hi) tab.out.next (by decide)
      (fun i hi => (stay.later i hi).trans (h.clean _ (by omega)))
  obtain ⟨_,_,z,path⟩ := stages (P := P) ent independent live (by rw [pc]; exact last)
  have both : run P 1009 s = PMF.pure z := (resume 930).trans path.deterministic
  have loc : z.pc = 816 := by rw [path.charged.next,pc]
  have out := path.output
  have high (i : ℕ) (lo : 258 ≤ i) (hi : i < 294) : z.mem i = u i :=
    (out.high _ lo (by omega)).trans (stay.earlier _ (by omega) hi)
  have retained : CacheRAM.Materialized 265 oldCache z.mem := by
    apply WarmClear.Caches.keep_cache raw
    intro i lo hi
    rw [CacheRAM.cells] at hi
    exact high _ (by omega) (by omega)
  have fr := table_frame path.exactPath.frame ent.high
  obtain ⟨_,base,len,data,read⟩ := fr.transfer tab.out (by decide) ent.cursor
  obtain ⟨rows,cols,mat,vec⟩ := out.bank
  have packed := WarmClear.Boundary.gram_words out.packed
  have cache := out.cache.flat
  rw [expected_columns] at packed
  rw [expected_chart] at cache
  refine ⟨u,y,z,law,tab.out,pc,(stay.earlier _ le_rfl (by decide)).trans link,tab.out.next,
    path.deterministic,both,loc,path.copy.live,out.root,(high _ (by decide) (by decide)).trans gap,
    base,len,read,?_,data,rows.trans ent.rows,cols.trans ent.rank,mat.trans ent.matrixPtr,
    vec.trans ent.targetPtr,retained,old_incompatible retained,?_,out.cols,out.cachePtr,out.cursor,
    packed,cache,out.resident.clean,path.billed,?_⟩
  · intro i
    have := show i.val < 4 from i.isLt
    exact (high _ (by omega) (by omega)).trans (grid i)
  · rw [out.resident.scale,ColdCache.Boundary.changed.2.2.1]
    rfl
  · intro k
    rw [LinftySVP.Algorithm.run_add,both,PMF.pure_bind]

#print axioms relocated
end Boundary
end CVPRelease.RoundStart
