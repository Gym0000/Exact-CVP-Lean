import ExactCVP.ReleaseRectangleCode

/-! # Re-entering the same visit site after a stochastic tile -/
namespace CVPRelease.Rectangle
open LinftySVP.Algorithm (Program State Memory addressBits)
open LinftySVP.Algorithm.Structured (testState testState_pc)
open CVP.Checks.AVW.Minimum (Coord)
open CVPRelease.ScheduleRAM
open Adaptive (Charge)
open FullTile (Locations)
open Arena (atOffset)
open CVPRelease.Flow (Exit)

variable {a b c d N w pc i p B : ℕ} {J : Split.IntInput a b c d} {l : Locations}
    {H Z : Program} {s : State} {xs : List (Idx a b c N)} {g : Idx a b c N}
    {original : Memory} {y : Exit (Option (Coord N))} {q : Reply a b c} {pos : 0 < N}
    {bill : Charge}

def afterCap (pc a b c U : ℕ) : Charge :=
  ⟨6,(budget 5 (indexWidth a b c + U)).time + (9 + addressBits pc + indexWidth a b c)⟩

theorem restored (r : Resident l J N w original i p s) (active : 0 < s.mem 150)
    (res : BlockVisit.End Z s (atOffset l p) J g pos q bill y) :
    Cursor (atOffset l p) a b c d N i y.state.mem ∧ 0 < y.state.mem 150 ∧
    Sources (atOffset l (BlockVisit.frontier (atOffset l p) J g)) J y.state.mem := by
  have regs := res.original.regs
  have a := res.state.args
  have keep := r.cur.cur.keep (u := y.state.mem) (fun j lo hi => res.control j lo (by omega))
  have high := BlockVisit.pad_le (atOffset l p) J g
  exact ⟨⟨⟨regs.lenX,regs.lenY,regs.lenZ,regs.stride,regs.side,regs.x,regs.y,regs.z,regs.scratch⟩,
    ⟨a.aLen,a.bLen,a.cLen,a.dim,a.side,a.xb,a.yb,a.zb⟩,keep⟩,
    by rw [res.control 150 le_rfl (by decide)]; exact active,
    ⟨layout_shift (l := atOffset l p) r.data.layout high,res.original.xs,res.original.ys,res.original.zs,res.clean⟩⟩

theorem advance (r : Resident l J N w original i p s) (active : 0 < s.mem 150)
    (res : BlockVisit.End Z s (atOffset l p) J g pos q bill y)
    (rows : FullTile.Bounds w J) (sizes : FullTile.Sizes a b c l.pad N d B)
    (more : (Split.schedule a b c N).drop (i+1) = xs)
    (start : s.pc = pc+8) (pl : Sites H pc Z) :
    ∃ t fee, Adaptive.Move H epilogueWrites (afterCap pc a b c (Arena.width B w)) y.state t fee ∧
      ready pc Z l J N w original xs t ∧
      Incumbent.Cached J (BlockVisit.change J pos g q y.value) t.mem := by
  have h : Positive a b c N := ⟨J.ha,J.hb,J.hc,pos⟩
  obtain ⟨cur,go,data⟩ := restored r active res
  let f := BlockVisit.frontier (atOffset l p) J g
  have loc : y.state.pc = pc + 8 + (926+16*Z.length) := by
    rw [res.pc,BlockVisit.size,start]
  have here : Guest.Placed H y.state.pc (code epilogue y.state.pc) := by
    rw [epilogue_image,loc]; exact pl.advance
  obtain ⟨u,act,adv⟩ := epilogue_placed h ⟨cur.cur,go⟩ res.ptr res.live here
  have fetch : H[u.pc]? = some (.jmpPos 150 pc) := by rw [act.next,loc]; exact pl.back
  have endAt := adv.cur.remaining
  rw [more] at endAt
  have jump := Clear.Path.jump (E := epilogueWrites) act.live fetch endAt.length
  have consumed : i+1 ≤ (Split.schedule a b c N).length := by
    rw [← count_eq]; exact adv.cur.le
  have bound : f ≤ l.pad+(i+1)*Arena.stride N d w := Arena.extend rows g r.high
  have sz := (Arena.uniform sizes J pos bound consumed).scratch
  have len : xs.length ≤ count a b c N := by rw [← more,count_eq,List.length_drop]; omega
  have width : epilogueWidth a b c f ≤ indexWidth a b c + Arena.width B w := by
    rw [epilogueWidth_eq,indexWidth_eq]; exact Nat.add_le_add_left sz _
  have paid := act.move.bound.2.trans (budget_mono (n := 5) width).2
  let t := testState 150 pc u
  let fee : Charge := ⟨6,Clear.blockCharge epilogueOps y.state.mem +
    (9 + addressBits pc + addressBits xs.length)⟩
  have move : Adaptive.Move H epilogueWrites (afterCap pc a b c (Arena.width B w)) y.state t fee :=
    ⟨act.move.path.join jump, le_rfl, Nat.add_le_add paid
      (Nat.add_le_add_left ((Nat.size_le_size len).trans h.count_size) _)⟩
  have perm := epilogue_protected act.frame
  have cache := preserve perm res.state.cache
  have next : t.pc = entry pc Z xs.length := by
    rw [show t = testState 150 pc u from rfl,testState_pc,endAt.length,act.next,loc,entry,stop]
    split <;> split <;> omega
  have high : p ≤ f := BlockVisit.pad_le (atOffset l p) J g
  refine ⟨t,fee,move,⟨next,endAt,⟨i+1,f,adv.cursor (l := atOffset l p) cur,?_,r.low.trans high,bound,?_,
    move.path.live,move.well res.well⟩,⟨_,cache⟩⟩,cache⟩
  · exact data.keep (u := u.mem) (fun j hj => perm.high j (by omega))
  · intro j lo hi
    exact (perm.high j (by omega)).trans ((res.prior j lo (lt_of_lt_of_le hi r.low)).trans
      (r.prior j lo hi))

#print axioms afterCap
#print axioms advance
end CVPRelease.Rectangle
