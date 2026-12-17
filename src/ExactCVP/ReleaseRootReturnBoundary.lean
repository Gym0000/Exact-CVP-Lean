import ExactCVP.ReleaseRootReturnFixture
import ExactCVP.ReleaseRootReturnReads

/-! # Physical examples with no initialized scratch bank -/
namespace CVPRelease.RootReturn

open LinftySVP.Algorithm (Memory Program State bits addressBits run run_add)
open LinftySVP.Algorithm.Structured (At SameOutside fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open FlagImage (Local Stage)
open Spec (Basis Coeff)
open ScoreRAM (clearedX clearedV)
open CVPBase.Distance (denominator)
open ForestLoop (Batch Ready AtPC cursor)
open CVPRelease.Flow (Exit)

namespace Test

/-- An arbitrary caller prefix and suffix surround the original-rank
empty forest. The first free word is 260, immediately after the basis. -/
theorem linked_empty (dirty : Memory) (time peak : ℕ) (before rest : Program) :
    let P := before ++ forestCold emptyBody before.length ++ rest
    let s := initial dirty before.length time peak
    ∃ b ν, CVPRelease.Flow.Segment P s b ν ∧
      ν.map (fun y : Exit (Coeff 1) => winner 1 y.state.mem) = PMF.pure 0 ∧
      ∀ y ∈ ν.support, y.state.halted = false ∧
        Edge.RowAt y.state.mem (y.state.mem 217).toNat (0 : Coeff 1) ∧
        y.state.mem 257 = dirty 257 ∧ Guest.Clean (y.state.mem 225).toNat y.state.mem := by
  intro P s
  have pl : Guest.Placed P s.pc (forestCold emptyBody s.pc) :=
    Dock.placed_between before _ rest
  obtain ⟨b,ν,seg,law,post⟩ := empty_cold (original dirty before.length time peak) pl
  refine ⟨b,ν,seg,law,?_⟩
  intro y hy
  obtain ⟨live,row,gap,clean⟩ := post y hy
  exact ⟨live,row,gap.trans (by simp [initial,bank,src,Finsupp.update_apply]),clean⟩

open DirectPick.Test (root)

/-- Standalone return-state fixture. The six words before the single
row and the unused word after it do not contribute to the count. -/
noncomputable def returned (v : Memory) (pc time peak : ℕ) : State :=
  let a := ((v.update 117 1).update 118 280).update 113 282
  let b := ((a.update 161 (-7)).update 171 0).update 126 (-99)
  let c := ((b.update 279 17).update 280 (-3)).update 281 29
  ⟨pc,c.filter (fun i => i < 282),false,time,peak⟩

theorem signed_back {v : Memory} (h : Stored sample 260 v) (pc time peak : ℕ) :
    Back sample 260 280 282 [root] (returned v pc time peak) := by
  have fr : Kept 274 v (returned v pc time peak).mem := by
    intro i lo hi
    have low : i < 282 := by omega
    simp [returned,Finsupp.update_apply,low,show i ≠ 281 by omega,show i ≠ 280 by omega,
      show i ≠ 279 by omega,show i ≠ 126 by omega,show i ≠ 171 by omega,show i ≠ 161 by omega,
      show i ≠ 113 by omega,show i ≠ 118 by omega,show i ≠ 117 by omega]
  refine ⟨h.keep fr le_rfl (by simp [returned,Finsupp.update_apply]),by decide,?_,?_,?_,
    ?_,by decide,?_,rfl⟩
  · simp [returned,Finsupp.update_apply]
  · simp [returned,Finsupp.update_apply]
  · simp [returned,Finsupp.update_apply]
  · intro i j
    fin_cases i
    fin_cases j
    simp [returned,Finsupp.update_apply,root]
  · intro i hi
    simp [returned,Nat.not_lt.mpr hi]

/-- At the real list exit, the signed root is the sole row. At the
cold exit, the answer is copied, both sentinel words survive, and
the free pointer is advanced past the answer. -/
theorem signed {v : Memory} (h : Stored sample 260 v) (before rest : Program) (time peak : ℕ) :
    let P := before ++ cold before.length ++ rest
    let s := returned v before.length time peak
    ∃ j u l e z, Cold sample 260 280 282 [root] P s u l e z ∧
      run P 46 s = PMF.pure u ∧ u.mem 126 = -99 ∧ u.mem 128 = 1 ∧ u.mem 129 = 282 ∧
      run P (46+j) s = PMF.pure l ∧ l.mem 41 = 1 ∧ l.mem 218 = 309 ∧ l.mem 248 = 310 ∧
      TrimRAM.readRows 1 l.mem = [root] ∧
      run P (46+(j+5+DirectPick.ticks 1 0 1)) s = PMF.pure z ∧
      z.pc = before.length+986 ∧ z.mem 217 = 313 ∧ z.mem 313 = -3 ∧ z.mem 225 = 314 ∧
      z.mem 279 = 17 ∧ z.mem 280 = -3 ∧ z.mem 281 = 29 ∧ Guest.Clean 314 z.mem := by
  intro P s
  have pl : Guest.Placed P s.pc (cold s.pc) := Dock.placed_between before _ rest
  obtain ⟨u,l,e,z,r⟩ := cold_execute (signed_back h before.length time peak) pl
  have out : sample.out [root] = [root] := DirectPick.Test.single_out
  have site : sample.site 280 282 [root] = ⟨309,259,259,310⟩ := rfl
  have list := r.list.result
  have result := r.chain.pick.result
  obtain ⟨j,_,early,_,late⟩ := r.path
  have tail := r.chain.pick.frame.tail
  rw [out,site] at list result tail
  rw [out] at late
  have answer := result.answer
  rw [result.winner,Int.toNat_natCast] at answer
  have cap := r.adapter.dirty
  have ptr := r.adapter.copied
  refine ⟨j,u,l,e,z,r,r.adapter.paid.path.run_eq,cap.trans ?_,
    ptr.2.1.trans r.adapter.back.count,ptr.2.2.trans r.adapter.back.free,early,
    list.count,list.source,list.free,list.decoded,late,r.pc,result.winner,answer 0,
    result.next,?_,?_,?_,tail⟩
  · simp [returned,Finsupp.update_apply]
  · rw [r.high 279 (by decide) (by decide)]
    simp [returned,Finsupp.update_apply]
  · rw [r.high 280 (by decide) (by decide)]
    simp [returned,Finsupp.update_apply]
  · rw [r.high 281 (by decide) (by decide)]
    simp [returned,Finsupp.update_apply]

#print axioms linked_empty
#print axioms signed_back
#print axioms signed

end Test
end CVPRelease.RootReturn
