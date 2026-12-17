import ExactCVP.ReleaseNextTurnPaid

/-! # Guard, descriptor load, pointer advance and clean-row reservation -/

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

variable {B d k n F : ℕ} {m : Memory} {r : Request}

/-- Header and actual signed descriptor words at the current cursor.
Here k counts the entries *after* this one. -/
structure Head (d k : ℕ) (r : Request) (m : Memory) : Prop where
  high : 257 ≤ d
  base : m 150 = (d:ℤ)
  count : m 151 = ((k+1:ℕ):ℤ)
  tag : m d = (r.kind:ℤ)
  left : m (d+1) = (r.x:ℤ)
  right : m (d+2) = (r.y:ℤ)

structure Loaded (d k : ℕ) (r : Request) (m : Memory) : Prop where
  one : m 20 = 1
  tag : m 21 = (r.kind:ℤ)
  x : m 22 = (r.x:ℤ)
  y : m 23 = (r.y:ℤ)
  test : m 24 = (r.kind:ℤ) - 1
  next : m 150 = ((d+3:ℕ):ℤ)
  left : m 151 = (k:ℤ)

theorem stop_checked (B : ℕ) (m : Memory) :
    ∃ u, Checked B stopOps m u [none] ∅ {20} ∧ u 20 = 1 := by
  have := room B
  refine ⟨_, ⟨?_, ?_, ?_, rfl, rfl, rfl⟩, ?_⟩
  · simp [stopOps,safeBlock,safeOp,Named.Op.lower,instruction,operands,memoryAddresses,capacity]
    omega
  · simp [stopOps,writesIn,Named.Op.lower,writeAddress]
  · simp [stopOps,readsIn,Reads,sources,Named.Op.lower,instruction]
  · simp [stopOps,evalBlock,Named.Op.lower,eval]

theorem addr_eq (a : ℕ) : addressBits a = a.size := rfl

theorem fetch_checked (h : Head d k r m) (hd : d.size ≤ B) (hk : (k+1).size ≤ B)
    (ht : r.kind ≤ 2) (hx : r.x.size ≤ B) (hy : r.y.size ≤ B) :
    ∃ u, Checked B fetchOps m u (fetchLog d r) (fetchReads d) fetchWrites ∧ Loaded d k r u := by
  have high := h.high
  have d0 : d ≠ 20 := by omega
  have d1 : d+1 ≠ 20 := by omega
  have d2 : d+1 ≠ 21 := by omega
  have d3 : d+1 ≠ 150 := by omega
  have d4 : d+2 ≠ 20 := by omega
  have d5 : d+2 ≠ 21 := by omega
  have d6 : d+2 ≠ 22 := by omega
  have d7 : d+2 ≠ 150 := by omega
  have free := room B
  have h1 := offset hd (by decide : 1 ≤ 32)
  have h2 := offset hd (by decide : 2 ≤ 32)
  have last := inside h2
  have small : r.kind.size ≤ 2 := Nat.size_le.mpr (by omega)
  have a : ((d:ℤ)+1).toNat = d+1 := by omega
  have b : ((d:ℤ)+1+1).toNat = d+2 := by omega
  have c : bits ((d:ℤ)+1) = (d+1).size := by rw [← Int.natCast_succ]; rfl
  have g : bits ((d:ℤ)+1+1) = (d+2).size := by rw [← Int.natCast_succ, ← Int.natCast_succ]; rfl
  have j : bits ((k:ℤ)+1) = (k+1).size := by rw [← Int.natCast_succ]; rfl
  have safe : safeBlock (window B) fetchOps m := by
    simp [fetchOps,safeBlock,safeOp,Named.Op.lower,instruction,eval,
      operands,memoryAddresses,Finsupp.update_apply,h.base,h.count,a,b,d0,d1,d2,d3,d4,d5,d6,d7,h.tag,h.left,h.right,
      c,g,j,addr_eq,capacity]
    omega
  have rd : readsIn (fetchReads d) fetchOps m := by
    simp [fetchReads,fetchOps,readsIn,Reads,sources,Named.Op.lower,instruction,eval,
      Finsupp.update_apply,h.base,a,b]
  have obs : blockLog fetchOps m = fetchLog d r := by
    simp [fetchLog,fetchOps,blockLog,indirect,Named.Op.lower,instruction,eval,
      Finsupp.update_apply,h.base,a,b,d0,d1,d2,d3,d4,d5,d6,d7,h.tag,h.left,h.right]
  have wr : writesIn fetchWrites fetchOps m := by
    simp [fetchWrites,fetchOps,writesIn,Named.Op.lower,writeAddress]
  refine ⟨_, ⟨safe,wr,rd,obs,rfl,rfl⟩, ?_⟩
  constructor <;> simp [fetchOps,evalBlock,Named.Op.lower,eval,
    Finsupp.update_apply,h.base,h.count,a,b,d0,d1,d2,d3,d4,d5,d6,d7,h.tag,h.left,h.right]
  omega

theorem pick_checked (one : m 20 = 1) (front : m 212 = (F:ℤ)) (rank : m 240 = (n:ℤ))
    (f : F.size ≤ B) (dim : n.size ≤ B) :
    ∃ u, Checked B pickOps m u [none,none,none] pickReads pickWrites ∧
      u 217 = (F:ℤ) ∧ u 225 = ((F+n:ℕ):ℤ) ∧ u 212 = ((F+n:ℕ):ℤ) := by
  have free := room B
  have sm := TurnTable.sum_size F n
  have hw : bits ((F:ℤ)+n) = (F+n).size := by rw [← Nat.cast_add]; rfl
  have safe : safeBlock (window B) pickOps m := by
    simp [pickOps,safeBlock,safeOp,Named.Op.lower,instruction,eval,operands,memoryAddresses,
      Finsupp.update_apply,one,front,rank,addr_eq,hw,capacity]
    omega
  refine ⟨_, ⟨safe,?_,?_,rfl,rfl,rfl⟩,?_⟩
  · simp [pickOps,pickWrites,writesIn,Named.Op.lower,writeAddress]
  · simp [pickOps,pickReads,readsIn,Reads,sources,Named.Op.lower,instruction]
  · simp [pickOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,one,front,rank]

#print axioms stop_checked
#print axioms fetch_checked
#print axioms pick_checked

end CVPRelease.NextTurn
