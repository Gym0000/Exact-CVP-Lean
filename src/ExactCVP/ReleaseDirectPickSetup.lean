import ExactCVP.ReleaseDirectPickCode

/-! # Executing all descriptor and frontier calculations -/

namespace CVPRelease.DirectPick

open LinftySVP.Algorithm (Memory Program State bits addressBits run)
open LinftySVP.Algorithm.Structured (SameOutside At fragment fragment_length fragment_seq)
open RSA.Machine.Primitives (coinFree)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Edge (Fits TableAt RowAt ExactRun)
open ScoreRAM (clearedX clearedV)

open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)

variable {m n u w : ℕ} {d : Site} {W : Window} {s v z : Memory}
  {A : Basis m n} {t : Fin m → ℚ} {xs : List (Coeff n)}

structure Loaded (d : Site) (m n u : ℕ) (v : Memory) : Prop where
  zero : v 20 = 0
  leftCount : v 200 = (u:ℤ)
  rightCount : v 201 = 1
  left : v 203 = (d.rows:ℤ)
  right : v 204 = (d.free:ℤ)
  shift : v 205 = (d.free:ℤ)
  dim : v 210 = (m:ℤ)
  stride : v 211 = (n:ℤ)
  matrix : v 212 = (d.matrix:ℤ)
  target : v 213 = (d.target:ℤ)

theorem load_exact (b : Bounds d m n u) (room : finish d u n ≤ W.hi)
    (h : Args d m n u s) :
    ∃ v, ExactRun W (block loadOps) s v 10 regs ∧ Loaded d m n u v := by
  have hi := b.high
  obtain ⟨_,_,_,e,f,g⟩ := b
  unfold finish at room
  have hu : addressBits u ≤ (W.env 0).width := address_word (by omega)
  have hm : addressBits m ≤ (W.env 0).width := address_word (by omega)
  have hn : addressBits n ≤ (W.env 0).width := address_word (by omega)
  have hr : addressBits d.rows ≤ (W.env 0).width := address_word (by omega)
  have hx : addressBits d.matrix ≤ (W.env 0).width := address_word (by omega)
  have ht : addressBits d.target ≤ (W.env 0).width := address_word (by omega)
  have hf : addressBits d.free ≤ (W.env 0).width := address_word (by omega)
  have ho : bits 1 ≤ (W.env 0).width := address_word (i:=1) (by omega)
  have safe : safeBlock W loadOps s := by
    simp [loadOps,safeBlock,safeOp,LinftySVP.Algorithm.Structured.Named.Op.lower,
      instruction,eval,operands,memoryAddresses,Finsupp.update_apply,
      h.count,h.source,h.free,h.dim,h.stride,h.matrix,h.target,hu,hm,hn,hr,hx,ht,hf]
    change 1 ≤ (W.env 0).width at ho
    omega
  have wr : writesIn regs loadOps s := by
    simp [loadOps,writesIn,LinftySVP.Algorithm.Structured.Named.Op.lower,writeAddress,regs]
  refine ⟨_,ExactRun.ofBlock loadOps safe wr,?_⟩
  constructor <;> simp [loadOps,evalBlock,LinftySVP.Algorithm.Structured.Named.Op.lower,
    eval,Finsupp.update_apply,h.count,h.source,h.free,h.dim,h.stride,h.matrix,h.target]

structure Pointers (d : Site) (u n : ℕ) (z : Memory) : Prop where
  winner : z 217 = ((bases d u n).answer : ℤ)
  next : z 225 = (finish d u n : ℤ)

theorem alloc_exact (b : Bounds d m n u) (room : finish d u n ≤ W.hi)
    (h : Loaded d m n u v) :
    ∃ z, ExactRun W (block allocOps) v z 6 regs ∧
      SparsePairs.Args (bases d u n) m n u 1 z ∧ Pointers d u n z := by
  have hi := b.high
  unfold finish at room
  have hu : addressBits u ≤ (W.env 0).width := address_word (by omega)
  have hn : addressBits n ≤ (W.env 0).width := address_word (by omega)
  have hf : addressBits d.free ≤ (W.env 0).width := address_word (by omega)
  have hp : bits ((u:ℤ)*n) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul]; exact address_word (by omega)
  have hs : bits ((d.free:ℤ)+n) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]; exact address_word (by omega)
  have hk : bits ((d.free:ℤ)+n+u*n) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul,← Nat.cast_add,← Nat.cast_add]; exact address_word (by omega)
  have ha : bits ((d.free:ℤ)+n+u*n+u) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul,← Nat.cast_add,← Nat.cast_add,← Nat.cast_add]
    exact address_word (by omega)
  have safe : safeBlock W allocOps v := by
    simp [allocOps,safeBlock,safeOp,LinftySVP.Algorithm.Structured.Named.Op.lower,
      instruction,eval,operands,memoryAddresses,Finsupp.update_apply,
      h.leftCount,h.stride,h.right,h.zero,hu,hn,hf,hp,hs,hk,ha]
    omega
  have wr : writesIn regs allocOps v := by
    simp [allocOps,writesIn,LinftySVP.Algorithm.Structured.Named.Op.lower,writeAddress,regs]
  refine ⟨_,ExactRun.ofBlock allocOps safe wr,⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩,
    ⟨?_,?_⟩⟩ <;> simp [allocOps,evalBlock,LinftySVP.Algorithm.Structured.Named.Op.lower,
      eval,Finsupp.update_apply,bases,finish,h.leftCount,h.rightCount,h.left,h.right,h.shift,
      h.stride,h.dim,h.matrix,h.target,h.zero]

/-- Resident search arguments established solely by the two blocks. -/
theorem prepare (h : Input d A t xs s) (room : finish d xs.length n ≤ W.hi) :
    ∃ v, ExactRun W setup s v 16 regs ∧
      SparsePairs.Resident (bases d xs.length n) A t xs [0] 0 v ∧
      Pointers d xs.length n v := by
  obtain ⟨a,first,args⟩ := load_exact h.bounds room h.args
  obtain ⟨v,second,loaded,ptr⟩ := alloc_exact h.bounds room args
  have path := first.seq second
  have keep (i : ℕ) (hi : 258 ≤ i) : v i = s i :=
    path.frame i (fun x => by have := regs_range x; omega)
  have zero (j : Fin n) : v (d.free+j.val) = 0 :=
    (keep _ (h.bounds.high.trans (Nat.le_add_right ..))).trans
      (h.tail _ (Nat.le_add_right ..))
  refine ⟨v,path,⟨loaded,?_,?_,?_,?_,?_⟩,ptr⟩
  · intro i j
    exact (keep _ ((h.bounds.rows.trans (Nat.le_add_right ..)).trans
      (Nat.le_add_right ..))).trans (h.rows i j)
  · intro i j
    have eq : i = ⟨0,by simp⟩ := Fin.ext (by
      have hi : i.val < 1 := i.isLt
      change i.val = 0
      omega)
    subst i
    change v (d.free + 0*n + j.val) = 0
    rw [Nat.zero_mul,Nat.add_zero,zero]
  · exact zero
  · intro i j
    exact (keep _ ((h.bounds.matrix.trans (Nat.le_add_right ..)).trans
      (Nat.le_add_right ..))).trans (h.matrix i j)
  · intro i
    exact (keep _ (h.bounds.target.trans (Nat.le_add_right ..))).trans (h.target i)

#print axioms load_exact
#print axioms alloc_exact
#print axioms prepare

end CVPRelease.DirectPick
