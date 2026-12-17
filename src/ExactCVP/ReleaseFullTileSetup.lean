import ExactCVP.ReleaseFullTileLayout

/-! # Computing all pointers from the side, stride and first scratch word -/
namespace CVPRelease.FullTile

open CVP.BlockSearch
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun TableAt FitsTable RowAt)
open Split (IntTable)


def padOps : Ops :=
  [.const ⟨20, by decide⟩ 0,
   .add ⟨203, by decide⟩ ⟨104, by decide⟩ ⟨20, by decide⟩,
   .add ⟨205, by decide⟩ ⟨103, by decide⟩ ⟨20, by decide⟩,
   .add ⟨210, by decide⟩ ⟨104, by decide⟩ ⟨20, by decide⟩,
   .mul ⟨21, by decide⟩ ⟨104, by decide⟩ ⟨103, by decide⟩,
   .add ⟨120, by decide⟩ ⟨111, by decide⟩ ⟨21, by decide⟩,
   .add ⟨121, by decide⟩ ⟨120, by decide⟩ ⟨21, by decide⟩,
   .add ⟨122, by decide⟩ ⟨121, by decide⟩ ⟨21, by decide⟩]

def squareOps : Ops :=
  [.add ⟨254, by decide⟩ ⟨122, by decide⟩ ⟨20, by decide⟩,
   .mul ⟨21, by decide⟩ ⟨203, by decide⟩ ⟨203, by decide⟩,
   .add ⟨123, by decide⟩ ⟨122, by decide⟩ ⟨21, by decide⟩,
   .add ⟨124, by decide⟩ ⟨123, by decide⟩ ⟨21, by decide⟩,
   .add ⟨212, by decide⟩ ⟨124, by decide⟩ ⟨21, by decide⟩]

def setup : Text := .seq (block padOps) (block squareOps)
def setupWrites : Finset ℕ := rg 20 2 ∪ rg 120 5 ∪ {203,205,210,212,254}

theorem mem_setupWrites {i : ℕ} : i ∈ setupWrites ↔
    ((20 ≤ i ∧ i < 22) ∨ (120 ≤ i ∧ i < 125)) ∨ i = 203 ∨ i = 205 ∨ i = 210 ∨
      i = 212 ∨ i = 254 := by
  simp only [setupWrites, Finset.mem_union, mem_rg, Finset.mem_insert, Finset.mem_singleton]

variable {W : Window} {m : Memory} {h T d : ℕ}

structure Scratch (h T d : ℕ) (m : Memory) : Prop where
  zero : m 20 = 0
  side : m 203 = (T : ℤ)
  dim : m 205 = (d : ℤ)
  dock : m 210 = (T : ℤ)
  y : m 120 = ((h+T*d : ℕ) : ℤ)
  z : m 121 = ((h+T*d+T*d : ℕ) : ℤ)
  ab : m 122 = (src h T d : ℤ)

theorem padOps_exact (hi : 258 ≤ h) (ht : 0 < T) (endB : base h T d ≤ W.hi)
    (start : m 111 = (h : ℤ)) (side : m 104 = (T : ℤ)) (dim : m 103 = (d : ℤ)) :
    ∃ u, ExactRun W (block padOps) m u 8 setupWrites ∧ Scratch h T d u := by
  have wt : addressBits T ≤ (W.env 0).width := address_word ((side_le h T d).trans endB)
  have wd : addressBits d ≤ (W.env 0).width := address_word ((stride_le ht h d).trans endB)
  unfold base src triple at endB
  have wz : bits (0 : ℤ) ≤ (W.env 0).width := Nat.zero_le _
  have wh : addressBits h ≤ (W.env 0).width := address_word (i := h) (by omega)
  have wp : bits ((T*d : ℕ) : ℤ) ≤ (W.env 0).width := address_word (i := T*d) (by omega)
  have wy : bits ((h+T*d : ℕ) : ℤ) ≤ (W.env 0).width := address_word (i := h+T*d) (by omega)
  have wc : bits ((h+T*d+T*d : ℕ) : ℤ) ≤ (W.env 0).width :=
    address_word (i := h+T*d+T*d) (by omega)
  have safe : safeBlock W padOps m := by
    simp [padOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, start, side, dim, wt, wd, wz, wh]
    simp only [← Nat.cast_mul, ← Nat.cast_add, wp, wy, wc, and_true]
    omega
  have writes : writesIn setupWrites padOps m := by
    simp [padOps,writesIn,Named.Op.lower,Op.writeAddress,mem_setupWrites]
  refine ⟨_,ExactRun.ofBlock _ safe writes,?_⟩
  constructor <;> simp [padOps,evalBlock,Named.Op.lower,Op.eval,Finsupp.update_apply,
    start,side,dim,src,triple,add_assoc]

theorem squareOps_exact (hi : 258 ≤ h) (endB : base h T d ≤ W.hi) (s : Scratch h T d m) :
    ∃ u, ExactRun W (block squareOps) m u 5 setupWrites ∧ Pointers h T d u := by
  have wt : addressBits T ≤ (W.env 0).width := address_word ((side_le h T d).trans endB)
  have hs : h ≤ src h T d := Nat.le_add_right ..
  unfold base triple at endB
  have wz : bits (0 : ℤ) ≤ (W.env 0).width := Nat.zero_le _
  have wh : addressBits (src h T d) ≤ (W.env 0).width :=
    address_word (i := src h T d) (by omega)
  have wp : bits ((T*T : ℕ) : ℤ) ≤ (W.env 0).width := address_word (i := T*T) (by omega)
  have wy : bits ((src h T d+T*T : ℕ) : ℤ) ≤ (W.env 0).width :=
    address_word (i := src h T d+T*T) (by omega)
  have wc : bits ((src h T d+T*T+T*T : ℕ) : ℤ) ≤ (W.env 0).width :=
    address_word (i := src h T d+T*T+T*T) (by omega)
  have safe : safeBlock W squareOps m := by
    simp [squareOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, s.zero, s.side, s.ab, wt, wz, wh]
    simp only [← Nat.cast_mul, ← Nat.cast_add, wp, wy, wc, and_true]
    omega
  have writes : writesIn setupWrites squareOps m := by
    simp [squareOps,writesIn,Named.Op.lower,Op.writeAddress,mem_setupWrites]
  refine ⟨_,ExactRun.ofBlock _ safe writes,?_,?_,?_,?_,?_,?_,?_,⟨?_,?_,?_⟩⟩ <;>
    simp [squareOps,evalBlock,Named.Op.lower,Op.eval,Finsupp.update_apply,
      s.zero,s.side,s.dim,s.dock,s.y,s.z,s.ab,base,triple,add_assoc]

theorem setup_exact (hi : 258 ≤ h) (ht : 0 < T) (endB : base h T d ≤ W.hi)
    (start : m 111 = (h : ℤ)) (side : m 104 = (T : ℤ)) (dim : m 103 = (d : ℤ)) :
    ∃ u, ExactRun W setup m u 13 setupWrites ∧ Pointers h T d u := by
  obtain ⟨v,left,ptr⟩ := padOps_exact hi ht endB start side dim
  obtain ⟨u,right,done⟩ := squareOps_exact hi endB ptr
  exact ⟨u,left.seq right,done⟩

#print axioms setup
#print axioms setup_exact

end CVPRelease.FullTile
