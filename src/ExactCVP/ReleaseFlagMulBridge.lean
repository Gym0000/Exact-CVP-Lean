import ExactCVP.ReleaseFlagMulBasis

/-!
# Handoff to the row-major accumulator pass

Registers 210 through 215 survive both passes. The bridge takes the
destination for the square multiplier from 216 and adds n² to obtain 217.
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

variable {W : Window} {m n x a b d wx wu wv : ℕ} {s u : Mem}
    {X : Data m n} {y : Column m} {U V : Tiny.Change n}

/-- The three sources can overlap. The destination is above all three. -/
structure Layout (x a b d m n : ℕ) : Prop where
  xHigh : 257 < x
  uHigh : 257 < a
  vHigh : 257 < b
  xEnd : square x m n ≤ d
  uEnd : a+n*n ≤ d
  vEnd : b+n*n ≤ d

/-- Complete six-word entry header and the three resident sources. -/
structure Input (x a b d : ℕ) (X : Data m n) (y : Column m) (U V : Tiny.Change n)
    (s : Mem) : Prop extends BasisInput x b d X y V s where
  left : s 213 = a
  prior : Stored s a U

theorem Layout.high (l : Layout x a b d m n) : 257 < d := by
  have := l.uHigh
  have := l.uEnd
  omega

theorem Layout.basis (l : Layout x a b d m n) (room : frontier d m n ≤ W.hi) :
    BasisLayout W x b d m n :=
  ⟨l.xHigh,l.vHigh,l.xEnd,l.vEnd,(Nat.le_add_right ..).trans room⟩

theorem Layout.mul (l : Layout x a b d m n) (room : frontier d m n ≤ W.hi) :
    MulLayout W a b (square d m n) n n := by
  have endU := l.uEnd
  have endV := l.vEnd
  have big := l.high
  have hn := (l.basis room).space.rows
  have base : d ≤ square d m n := Nat.le_add_right ..
  have hi := (l.basis room).room
  exact ⟨⟨by omega,room,hn,hn⟩,l.uHigh,by omega,l.vHigh,by omega,
    Or.inl (endU.trans base),Or.inl (endV.trans base)⟩

def bridge : Ops :=
  [.const ⟨201,by decide⟩ 0,
   .add ⟨200,by decide⟩ ⟨211,by decide⟩ ⟨201,by decide⟩,
   .add ⟨202,by decide⟩ ⟨214,by decide⟩ ⟨201,by decide⟩,
   .add ⟨203,by decide⟩ ⟨211,by decide⟩ ⟨201,by decide⟩,
   .add ⟨204,by decide⟩ ⟨213,by decide⟩ ⟨201,by decide⟩,
   .add ⟨205,by decide⟩ ⟨216,by decide⟩ ⟨201,by decide⟩,
   .mul ⟨217,by decide⟩ ⟨211,by decide⟩ ⟨211,by decide⟩,
   .add ⟨217,by decide⟩ ⟨216,by decide⟩ ⟨217,by decide⟩]

noncomputable def bridgeWrites : Finset ℕ := insert 217 (Finset.Icc 200 205)

/-- All possible writes after the packed pass returns. -/
noncomputable def suffixWrites (d m n : ℕ) := bridgeWrites ∪ area (square d m n) n n

noncomputable def writes (d m n : ℕ) := basisWrites d m n ∪ suffixWrites d m n

theorem mem_suffixWrites {i : ℕ} :
    i ∈ suffixWrites d m n ↔ i = 217 ∨ 200 ≤ i ∧ i ≤ 205 ∨ i = 256 ∨
      75 ≤ i ∧ i ≤ 99 ∨ square d m n ≤ i ∧ i < frontier d m n := by
  simp only [suffixWrites, bridgeWrites, area, frontier, Finset.mem_union, Finset.mem_insert,
    Finset.mem_Icc, Finset.mem_Ico, show ctl = 256 from rfl, or_assoc]

theorem mem_writes {i : ℕ} :
    i ∈ writes d m n ↔ i = 256 ∨ 75 ≤ i ∧ i ≤ 99 ∨ 200 ≤ i ∧ i ≤ 205 ∨
      i = 216 ∨ i = 217 ∨ d ≤ i ∧ i < frontier d m n := by
  have start : d ≤ square d m n := Nat.le_add_right ..
  have stop : square d m n ≤ frontier d m n := Nat.le_add_right ..
  rw [writes, Finset.mem_union, mem_basisWrites, mem_suffixWrites]
  omega

theorem preserved (high : 257 < d) (fr : SameOutside (writes d m n) s u) :
    Preserved d (frontier d m n) s u := by
  have le : d ≤ frontier d m n := (Nat.le_add_right d ((n+1)*m)).trans (Nat.le_add_right ..)
  refine ⟨le, ?_, ?_, ?_⟩
  · intro i lo hi
    exact fr _ (by rw [mem_writes]; omega)
  · intro i lo hi
    exact fr _ (by rw [mem_writes]; omega)
  · intro i hi
    exact fr _ (by rw [mem_writes]; omega)

theorem keep_packed {p : ℕ} (data : GramRAM.Packed s p X y)
    (agree : ∀ i, p ≤ i → i < square p m n → u i = s i) : GramRAM.Packed u p X y := by
  intro j hj r
  have stop := Nat.mul_le_mul_right m hj
  exact (agree _ (by omega) (by rw [square_eq]; omega)).trans (data j hj r)

theorem Preserved.stored {e p : ℕ} (fr : Preserved d e s u) (data : Stored s p U)
    (lo : 257 < p) (hi : p+n*n ≤ d) : Stored u p U := by
  intro i j
  have := Edge.flat_bound i j
  exact (fr.below _ (by unfold addr; omega) (by unfold addr; omega)).trans (data i j)

theorem Input.keep (h : Input x a b d X y U V s) (l : Layout x a b d m n)
    (fr : SameOutside (writes d m n) s u) : Input x a b d X y U V u := by
  have high := l.high
  have kept := preserved high fr
  have saved (i : ℕ) (lo : 210 ≤ i) (hi : i ≤ 215) := fr i (by rw [mem_writes]; omega)
  refine ⟨⟨(saved 210 le_rfl (by decide)).trans h.rows,
    (saved 211 (by decide) (by decide)).trans h.cols,
    (saved 212 (by decide) (by decide)).trans h.base,
    (saved 214 (by decide) (by decide)).trans h.right,
    (saved 215 (by decide) le_rfl).trans h.dst, ?_, kept.stored h.factor l.vHigh l.vEnd⟩,
    (saved 213 (by decide) (by decide)).trans h.left, kept.stored h.prior l.uHigh l.uEnd⟩
  exact keep_packed h.packed fun i lo hi =>
    kept.below i (l.xHigh.le.trans lo) (hi.trans_le l.xEnd)

theorem bridge_run (l : Layout x a b d m n) (room : frontier d m n ≤ W.hi)
    (h : Input x a b d X y U V s) (ptr : s 216 = square d m n) :
    Runs W (block bridge) s 8 bridgeWrites
      (fun u => MulHeader a b (square d m n) n n u ∧ u 217 = frontier d m n) := by
  have lay := l.mul room
  have reg := Grid.room lay.output
  have nw := address_word lay.output.rows
  have aw := address_word (w := W) (i := a) ((Nat.le_add_right ..).trans lay.leftRoom)
  have bw := address_word (w := W) (i := b) ((Nat.le_add_right ..).trans lay.rightRoom)
  have sw := address_word (l.basis room).room
  have prod := address_word (w := W) (i := n*n) ((Nat.le_add_left ..).trans lay.leftRoom)
  simp only [Nat.cast_mul] at prod
  have safe : safeBlock W bridge s := by
    simp [bridge,safeBlock,safeOp,Named.Op.lower,bank,
      LinftySVP.Algorithm.Structured.Op.instruction,LinftySVP.Algorithm.Structured.Op.eval,
      memoryAddresses,operands,Finsupp.update_apply,h.cols,h.left,h.right,ptr]
    simp at nw aw bw sw
    omega
  have wr : writesIn bridgeWrites bridge s := by
    simp [bridge,bridgeWrites,writesIn,Named.Op.lower,bank,
      LinftySVP.Algorithm.Structured.Op.writeAddress]
  apply Runs.block _ safe wr
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩
  all_goals simp [bridge,evalBlock,Named.Op.lower,bank,LinftySVP.Algorithm.Structured.Op.eval,
    Finsupp.update_apply,h.cols,h.left,h.right,ptr,frontier]

#print axioms bridge
#print axioms mem_writes
#print axioms Input.keep
#print axioms bridge_run

end CVPRelease.FlagMul

