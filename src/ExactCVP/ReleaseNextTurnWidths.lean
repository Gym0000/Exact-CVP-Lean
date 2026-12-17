import ExactCVP.ReleaseNextTurnFetch

/-! # Reading the original pairs and multiplying the label count -/

namespace CVPRelease.NextTurn

open LinftySVP.Algorithm (Memory Program State bits addressBits run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open scoped RSA.Machine.Primitives
open TurnTable (Request)
open Edge (Log)
open GridRAM (PairAt)
open FlagImage (Local)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open TapeRAM (readsIn Reads sources)
open Chunks (blockLog indirect)

def Positive (q : Grid.Width) := 0 < q.1 ∧ 0 < q.2

structure Row (m : Memory) (x : ℕ) (q : Grid.Width) : Prop where
  high : 257 ≤ x
  data : PairAt m x q
  pos : Positive q

variable {B x y L : ℕ} {u q : Grid.Width} {m v : Memory}

theorem Row.keep (row : Row m x q) (fr : ∀ i, 257 ≤ i → v i = m i) : Row v x q :=
  ⟨row.high, ⟨(fr x row.high).trans row.data.1,
    (fr (x+1) (Nat.le_succ_of_le row.high)).trans row.data.2⟩, row.pos⟩

theorem direct_checked (one : m 20 = 1) (src : m 22 = (x:ℤ)) (row : Row m x q)
    (hx : x.size ≤ B) (hn : q.1.size ≤ B) (hd : q.2.size ≤ B) :
    ∃ v, Checked B directOps m v (directLog x q) (directReads x) directWrites ∧
      PairAt v 152 q ∧ PairAt v 154 (0,1) := by
  have free := room B
  have high := row.high
  have last := inside (offset hx (by decide : 1 ≤ 32))
  have sm := offset hx (by decide : 1 ≤ 32)
  have a : ((x:ℤ)+1).toNat = x+1 := by omega
  have b : bits ((x:ℤ)+1) = (x+1).size := by rw [← Int.natCast_succ]; rfl
  have x1 : x+1 ≠ 152 := by omega
  have x2 : x+1 ≠ 22 := by omega
  have safe : safeBlock (window B) directOps m := by
    simp [directOps,safeBlock,safeOp,Named.Op.lower,instruction,eval,operands,memoryAddresses,
      Finsupp.update_apply,one,src,a,b,x1,x2,row.data.1,row.data.2,addr_eq,capacity]
    omega
  have rd : readsIn (directReads x) directOps m := by
    simp [directOps,directReads,readsIn,Reads,sources,Named.Op.lower,instruction,eval,
      Finsupp.update_apply,one,src,a]
  have obs : blockLog directOps m = directLog x q := by
    simp [directLog,directOps,blockLog,indirect,Named.Op.lower,instruction,eval,
      Finsupp.update_apply,one,src,a,x1,x2,row.data.1,row.data.2]
  have wr : writesIn directWrites directOps m := by
    simp [directOps,directWrites,writesIn,Named.Op.lower,writeAddress]
  refine ⟨_, ⟨safe,wr,rd,obs,rfl,rfl⟩, ?_⟩
  simp [directOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,one,src,a,x1,x2,
    row.data.1,row.data.2,PairAt]

/-- The tables can overlap, including at identical pair addresses. -/
theorem hot_checked (one : m 20 = 1) (left : m 22 = (x:ℤ)) (right : m 23 = (y:ℤ))
    (first : Row m x u) (second : Row m y q) (labels : m 122 = (L:ℤ))
    (hx : x.size ≤ B) (hy : y.size ≤ B) (hl : L.size ≤ B)
    (ha : u.1.size ≤ B) (hb : u.2.size ≤ B) (hc : q.1.size ≤ B) (hd : q.2.size ≤ B) :
    ∃ v, Checked B hotOps m v (hotLog x y u q) (hotReads x y) hotWrites ∧
      PairAt v 152 q ∧ PairAt v 156 u ∧ PairAt v 154 (L*u.1,u.2) := by
  have free := room B
  have high := first.high
  have high' := second.high
  have sm := offset hx (by decide : 1 ≤ 32)
  have sm' := offset hy (by decide : 1 ≤ 32)
  have endx := inside sm
  have endy := inside sm'
  have a : ((x:ℤ)+1).toNat = x+1 := by omega
  have b : bits ((x:ℤ)+1) = (x+1).size := by rw [← Int.natCast_succ]; rfl
  have c : ((y:ℤ)+1).toNat = y+1 := by omega
  have d : bits ((y:ℤ)+1) = (y+1).size := by rw [← Int.natCast_succ]; rfl
  have y1 : y+1 ≠ 152 := by omega
  have y2 : y+1 ≠ 23 := by omega
  have x1 : x ≠ 152 := by omega
  have x2 : x ≠ 23 := by omega
  have x3 : x ≠ 153 := by omega
  have x4 : x+1 ≠ 152 := by omega
  have x5 : x+1 ≠ 23 := by omega
  have x6 : x+1 ≠ 153 := by omega
  have x7 : x+1 ≠ 156 := by omega
  have x8 : x+1 ≠ 22 := by omega
  have safe : safeBlock (window B) hotOps m := by
    simp [hotOps,safeBlock,safeOp,Named.Op.lower,instruction,eval,operands,memoryAddresses,
      Finsupp.update_apply,one,left,right,a,b,c,d,y1,y2,x1,x2,x3,x4,x5,x6,x7,x8,
      first.data.1,first.data.2,second.data.1,second.data.2,labels,addr_eq,capacity]
    omega
  have rd : readsIn (hotReads x y) hotOps m := by
    simp [hotOps,hotReads,readsIn,Reads,sources,Named.Op.lower,instruction,eval,
      Finsupp.update_apply,one,left,right,a,c]
  have obs : blockLog hotOps m = hotLog x y u q := by
    simp [hotLog,hotOps,blockLog,indirect,Named.Op.lower,instruction,eval,
      Finsupp.update_apply,one,left,right,a,c,y1,y2,x1,x2,x3,x4,x5,x6,x7,x8,
      first.data.1,first.data.2,second.data.1,second.data.2]
  have wr : writesIn hotWrites hotOps m := by
    simp [hotOps,hotWrites,writesIn,Named.Op.lower,writeAddress]
  refine ⟨_, ⟨safe,wr,rd,obs,rfl,rfl⟩, ?_⟩
  simp [hotOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,one,left,right,a,c,
    y1,y2,x1,x2,x3,x4,x5,x6,x7,x8,first.data.1,first.data.2,second.data.1,second.data.2,
    labels,PairAt]

theorem ratio {i : ℕ} (pair : PairAt m i q) : GridArgs.ratioAt m i = GridSolve.decode q := by
  rw [GridArgs.ratioAt_eq, GridSolve.decode_eq, pair.1, pair.2, Int.cast_natCast, Int.cast_natCast]

/-- The identity also holds for a zero label count and for unreduced inputs. -/
theorem margin_eq (tags : m 122 = (L:ℤ)) (pair : PairAt m 156 u)
    (tol : PairAt m 154 (L*u.1,u.2)) :
    m 154 = m 122 * m 156 ∧ m 155 = m 157 ∧
    GridArgs.ratioAt m 154 = GridArgs.margin m (GridSolve.decode u) ∧
    (m 154:ℚ) / (m 155:ℚ) = GridArgs.margin m (GridArgs.ratioAt m 156) := by
  have eq : GridArgs.ratioAt m 154 = GridArgs.margin m (GridSolve.decode u) := by
    rw [ratio tol, GridArgs.margin, RationalChart.Exact.mul_eq, RationalChart.Exact.integer_eq,
      tags, Int.cast_natCast, GridSolve.decode_eq, GridSolve.decode_eq]
    simp [mul_div_assoc]
  refine ⟨?_,tol.2.trans pair.2.symm,eq,?_⟩
  · rw [tags,pair.1,tol.1,Nat.cast_mul]
  · rw [ratio pair,← eq,GridArgs.ratioAt_eq]

#print axioms direct_checked
#print axioms hot_checked
#print axioms margin_eq

end CVPRelease.NextTurn
