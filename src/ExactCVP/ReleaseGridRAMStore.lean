import ExactCVP.ReleaseGridRAMHeader

/-! # Two consecutive stores and the cumulative pair update -/

namespace CVPRelease.GridRAM

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis)
open scoped RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open Edge (ExactRun Observed Log)
open Chunks (indirect blockLog)

variable {W : Window} {s u : Memory} {m n g d j i a : ℕ} {q : Grid.Width}

/-- The output is deliberately unreduced. -/
def PairAt (s : Memory) (a : ℕ) (q : Grid.Width) : Prop :=
  s a = (q.1 : ℤ) ∧ s (a+1) = (q.2 : ℤ)

structure Cursor (a j : ℕ) (q : Grid.Width) (s : Memory) : Prop where
  left : s 33 = (j : ℤ)
  ptr : s 34 = (a : ℤ)
  num : s 35 = (q.1 : ℤ)
  den : s 36 = (q.2 : ℤ)

def beginOps : Ops :=
  [.mul r[33] r[30] r[37], .mul r[34] r[212] r[37],
   .const r[35] 1, .mul r[36] r[21] r[21]]

def advanceOps : Ops :=
  [.sub r[33] r[33] r[37], .mul r[35] r[35] r[31], .mul r[36] r[36] r[32]]

def emitOps : Ops :=
  [.store r[34] r[35], .add r[34] r[34] r[37],
   .store r[34] r[36], .add r[34] r[34] r[37]]

def firstPair : Text := .seq (block beginOps) (block emitOps)
def morePair : Text := .seq (block advanceOps) (block emitOps)

def fillText : Text := .seq firstPair (.whilePos r[33] morePair)

def fillTicks (l : ℕ) := 8 + (l * (7+3) + 3)

def cursorWrites : Finset ℕ := {33,34,35,36}

def fillWrites (d l : ℕ) := insert 256 cursorWrites ∪ rg d (2*l)

theorem mem_fill {l : ℕ} :
    a ∈ fillWrites d l ↔ (33 ≤ a ∧ a ≤ 36) ∨ a = 256 ∨ d ≤ a ∧ a < d+2*l := by
  simp only [fillWrites, cursorWrites, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_union, mem_rg]
  omega

theorem begin_exact (high : 257 < d) (top : d+2*count m n g ≤ W.hi)
    (fit : wordBound m n g ≤ W.width) (head : Header m n g s) (dst : s 212 = (d:ℤ)) :
    ∃ u, ExactRun W (block beginOps) s u 4 cursorWrites ∧
      Cursor d (last m n g) (term m n g 0) u := by
  have we : bits ((2 ^ exponent m n g : ℕ) : ℤ) ≤ (W.env 0).width := by
    apply data_word
    rw [Setup.bits_nat, Nat.size_pow]
    have : exponent m n g ≤ Grid.matrixHeight m n g := Nat.le_add_right _ _
    unfold wordBound at fit
    omega
  have we' : bits ((2 : ℤ) ^ exponent m n g) ≤ (W.env 0).width := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using we
  have wc : addressBits (last m n g) ≤ (W.env 0).width :=
    address_word (i := last m n g) (by unfold count at top; omega)
  have wd : addressBits d ≤ (W.env 0).width := address_word (i := d) (by omega)
  have wo : bits (1:ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W beginOps s := by
    simp [beginOps, safeBlock, safeOp, Named.Op.lower, instruction, operands, memoryAddresses,
      eval, Finsupp.update_apply, head.transitions, head.seed, head.one, dst, wd, wc, wo, we']
    omega
  have wr : writesIn cursorWrites beginOps s := by
    simp [beginOps, writesIn, Named.Op.lower, writeAddress, cursorWrites]
  refine ⟨_, ExactRun.ofBlock beginOps safe wr, ?_⟩
  rw [first_eq]
  constructor <;> simp [beginOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
    head.transitions, head.seed, head.one, dst]

theorem advance_exact (room : 256 < W.hi) (hj : j+1 ≤ W.hi)
    (fit : wordBound m n g ≤ W.width) (head : Header m n g s) (hi : i ≤ last m n g)
    (h : Cursor a (j+1) (term m n g i) s) :
    ∃ u, ExactRun W (block advanceOps) s u 3 cursorWrites ∧
      Cursor a j (term m n g (i+1)) u := by
  have wa : addressBits (term m n g i).1 ≤ (W.env 0).width :=
    data_word (z := ((term m n g i).1:ℤ)) ((term_fits hi).1.trans fit)
  have wb : addressBits (term m n g i).2 ≤ (W.env 0).width :=
    data_word (z := ((term m n g i).2:ℤ)) ((term_fits hi).2.trans fit)
  have wp : addressBits (ratio n).1 ≤ (W.env 0).width :=
    data_word (z := ((ratio n).1:ℤ)) ((ratio_fits m n g).1.trans fit)
  have wq : addressBits (ratio n).2 ≤ (W.env 0).width :=
    data_word (z := ((ratio n).2:ℤ)) ((ratio_fits m n g).2.trans fit)
  have wo : bits (1:ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have wc : bits ((j:ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word hj
  have safe : safeBlock W advanceOps s := by
    simp [advanceOps, safeBlock, safeOp, Named.Op.lower, instruction, operands, memoryAddresses,
      eval, Finsupp.update_apply, head.one, head.mulNum, head.mulDen, h.num, h.den, h.left,
      wa, wb, wp, wq, wo, wc]
    omega
  have wr : writesIn cursorWrites advanceOps s := by
    simp [advanceOps, writesIn, Named.Op.lower, writeAddress, cursorWrites]
  refine ⟨_, ExactRun.ofBlock advanceOps safe wr, ?_⟩
  rw [next_eq]
  constructor <;> simp [advanceOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
    head.one, head.mulNum, head.mulDen, h.ptr, h.num, h.den, h.left]

def emitLog (a : ℕ) (q : Grid.Width) : Log :=
  [some (.write a q.1), none, some (.write (a+1) q.2), none]

/-- Neither store reads the previous destination. The pointer is advanced
past the pair, including when it is the last pair in the reservation. -/
theorem emit_exact (high : 257 < a) (top : a+2 ≤ W.hi)
    (one : s 37 = 1) (h : Cursor a j q s)
    (wn : q.1.size ≤ W.width) (wd : q.2.size ≤ W.width) :
    (∃ u, ExactRun W (block emitOps) s u 4 {34,a,a+1} ∧ Cursor (a+2) j q u ∧ PairAt u a q) ∧
    Observed (block emitOps) s (emitLog a q) := by
  have wo : bits (1:ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have wa : addressBits a ≤ (W.env 0).width := address_word (i := a) (by omega)
  have wb : bits ((a:ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word (by omega)
  have wu : addressBits q.1 ≤ (W.env 0).width := data_word (z := (q.1 : ℤ)) wn
  have wv : addressBits q.2 ≤ (W.env 0).width := data_word (z := (q.2 : ℤ)) wd
  have eff : ((a:ℤ)+1).toNat = a+1 := by omega
  have ne₁ : 34 ≠ a := by omega
  have ne₂ : 37 ≠ a := by omega
  have ne₃ : 36 ≠ a := by omega
  have ne₄ : 34 ≠ a+1 := by omega
  have ne₅ : 37 ≠ a+1 := by omega
  have safe : safeBlock W emitOps s := by
    simp [emitOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands, memoryAddresses,
      Finsupp.update_apply, h.ptr, one, eff, ne₁, ne₂, ne₃, ne₄, ne₅, h.num, h.den, wo, wa, wb, wu, wv]
    omega
  have wr : writesIn {34,a,a+1} emitOps s := by
    simp [emitOps, writesIn, Named.Op.lower, writeAddress, eval, Finsupp.update_apply, h.ptr,
      one, eff, ne₁, ne₂]
  have path := ExactRun.ofBlock emitOps safe wr
  refine ⟨⟨_, path, ⟨(path.frame 33 (by simp; omega)).trans h.left, ?_,
    (path.frame 35 (by simp; omega)).trans h.num, (path.frame 36 (by simp; omega)).trans h.den⟩,
    ?_⟩, ?_⟩
  · simp [emitOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, h.ptr,
      one, eff, ne₁, ne₂, ne₄, ne₅]
    omega
  · simp [PairAt, emitOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, h.ptr,
      one, eff, ne₁, ne₂, ne₃, Ne.symm ne₁, Ne.symm ne₄, h.num, h.den]
  · apply Observed.ops _ (by simp [emitOps, Named.Op.lower])
    simp [emitLog, emitOps, blockLog, Named.Op.lower, instruction, eval, indirect,
      Finsupp.update_apply, h.ptr, one, eff, ne₁, ne₂, ne₃, h.num, h.den]

end CVPRelease.GridRAM
