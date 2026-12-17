import ExactCVP.ReleaseWeighAllRawRow

/-!
# Reading the interleaved rational array

Registers 32, 33 and 34 hold the remaining count, index and unit increment.
Registers 35 and 36 address the two fields. They all survive the row call.
-/

namespace CVPRelease.WeighAll

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open ScalarBounds (ratBits ratBits_le)
open IntegerTable (build rowText rowWrites RowInputs coinWidth)
open Suffix (minimum lookup)

/-- Valid input segment, including its last denominator. -/
structure Segment (W : Window) (a N : ℕ) : Prop where
  high : 257 < a
  top : a + 2*N ≤ W.hi

/-- Score fields in increasing index order, with positive rational denominators. -/
structure Source {N : ℕ} (m : Memory) (a : ℕ) (v : Fin N → Fraction) : Prop where
  base : m 220 = (a : ℤ)
  count : m 221 = (N : ℤ)
  num : ∀ i : Fin N, m (a + 2*i.val) = (v i).num
  den : ∀ i : Fin N, m (a + 2*i.val + 1) = ((v i).den : ℤ)

/-- Exactly the two fields required in the per-row registers. -/
structure Score (x : Fraction) (m : Memory) : Prop where
  num : m 213 = x.num
  den : m 214 = (x.den : ℤ)

structure Cursor (i j : ℕ) (m : Memory) : Prop where
  left : m 32 = (j : ℤ)
  index : m 33 = (i : ℤ)
  one : m 34 = 1

def walkWrites : Finset ℕ := rg 32 5 ∪ rg 213 2 ∪ {ctl}

@[simp] theorem mem_walkWrites {k : ℕ} :
    k ∈ walkWrites ↔ (32 ≤ k ∧ k < 37) ∨ (213 ≤ k ∧ k < 215) ∨ k = 256 := by
  simp only [walkWrites, Finset.mem_union, mem_rg, Finset.mem_singleton, or_assoc]
  rfl

def start : Text := block [.const r[33] 0, .const r[34] 1, .add r[32] r[221] r[33]]

def advance : Text := block [.add r[33] r[33] r[34], .sub r[32] r[32] r[34]]

def addresses : Text :=
  block [.add r[35] r[33] r[33], .add r[35] r[220] r[35], .add r[36] r[35] r[34]]

def loads : Text := .seq (.atom (.load r[213] r[35])) (.atom (.load r[214] r[36]))

def fetch : Text := .seq addresses loads

variable {W : Window} {m u : Memory} {N a w i j : ℕ} {v : Fin N → Fraction}

theorem Segment.room (s : Segment W a N) : ctl < W.hi := by
  change 256 < W.hi
  have := s.high
  have := s.top
  omega

theorem Segment.count (s : Segment W a N) : N ≤ W.hi := by
  have := s.top
  omega

theorem start_run (s : Segment W a N) (src : Source m a v) :
    Runs W start m 3 walkWrites (Cursor 0 N) := by
  have room : 256 < W.hi := s.room
  have wn : addressBits N ≤ (W.env 0).width := address_word s.count
  have w1 : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  apply Runs.block
  · simp [safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, memoryAddresses,
      operands, Finsupp.update_apply, src.count, wn, w1, show bits (0 : ℤ) = 0 from rfl]
    omega
  · simp [writesIn, Named.Op.lower, Op.writeAddress]
  · constructor <;> simp [evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, src.count]

theorem advance_run (s : Segment W a N) (eq : i+(j+1) = N) (c : Cursor i (j+1) m) :
    Runs W advance m 2 walkWrites (Cursor (i+1) j) := by
  have room : 256 < W.hi := s.room
  have count := s.count
  have wi : addressBits i ≤ (W.env 0).width := address_word (i := i) (by omega)
  have wj : bits ((j : ℤ)+1) ≤ (W.env 0).width := by
    simpa using address_word (w := W) (i := j+1) (by omega)
  have w1 : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  apply Runs.block
  · simp [safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, memoryAddresses,
      operands, Finsupp.update_apply, c.index, c.one, c.left, wi, wj, w1]
    omega
  · simp [writesIn, Named.Op.lower, Op.writeAddress]
  · constructor <;> simp [evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      c.index, c.one, c.left]

theorem addresses_run (s : Segment W a N) (src : Source m a v)
    (hi : i < N) (c : Cursor i j m) :
    Runs W addresses m 3 walkWrites (fun u =>
      u 35 = ((a+2*i : ℕ) : ℤ) ∧ u 36 = ((a+2*i+1 : ℕ) : ℤ) ∧ Cursor i j u) := by
  have room : 256 < W.hi := s.room
  have top := s.top
  have wi : addressBits i ≤ (W.env 0).width := address_word (i := i) (by omega)
  have wa : addressBits a ≤ (W.env 0).width := address_word (i := a) (by omega)
  have w1 : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have wd : bits ((i : ℤ)+i) ≤ (W.env 0).width := by
    simpa using address_word (w := W) (i := i+i) (by omega)
  have wp : bits ((a : ℤ)+(i+i : ℤ)) ≤ (W.env 0).width := by
    simpa using address_word (w := W) (i := a+(i+i)) (by omega)
  apply Runs.block
  · simp [safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, memoryAddresses,
      operands, Finsupp.update_apply, c.index, c.one, src.base, wi, wa, w1, wd, wp]
    omega
  · simp [writesIn, Named.Op.lower, Op.writeAddress]
  · simp [evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, c.index, c.one, src.base,
      two_mul]
    constructor <;> simp [Finsupp.update_apply, c.index, c.left, c.one]

theorem loads_run {p : ℕ} {x : Fraction} (room : ctl < W.hi) (low : 257 < p)
    (top : p+1 < W.hi) (ptr : m 35 = (p : ℤ)) (next : m 36 = ((p+1 : ℕ) : ℤ))
    (num : m p = x.num) (den : m (p+1) = (x.den : ℤ)) (c : Cursor i j m)
    (size : fieldBits x ≤ (W.env 0).width) :
    Runs W loads m 2 walkWrites (fun u => Score x u ∧ Cursor i j u) := by
  have first := Build.load_run (m := m) r[213] r[35] p room (E := walkWrites)
    (by simp) ptr (by omega) (by rw [num]; exact (fieldBits_le.mp size).1)
  let n := m.update 213 (m p)
  have other : n (p+1) = (x.den : ℤ) := by
    simp [n, Finsupp.update_apply, show p+1 ≠ 213 by omega, den]
  have second := Build.load_run (m := n) r[214] r[36] (p+1) room (E := walkWrites)
    (by simp) (by simpa [n, Finsupp.update_apply] using next) top
    (by rw [other]; exact (fieldBits_le.mp size).2)
  have path := first.seq second
  refine ⟨_, _, path.steps, le_rfl, ⟨?_, ?_⟩, path.frame, path.writes⟩
  · constructor <;> simp [n, Finsupp.update_apply, num, den, show p+1 ≠ 213 by omega]
  · constructor <;> simp [n, Finsupp.update_apply, c.index, c.left, c.one]

theorem fetch_run (s : Segment W a N) (src : Source m a v)
    (hi : i < N) (c : Cursor i j m) (size : fieldBits (v ⟨i, hi⟩) ≤ (W.env 0).width) :
    Runs W fetch m 5 walkWrites (fun u => Score (v ⟨i, hi⟩) u ∧ Cursor i j u) := by
  have low := s.high
  have top := s.top
  apply (addresses_run s src hi c).seq_same (j := 2)
  rintro u fr ⟨p, q, h⟩
  exact loads_run s.room (by omega : 257 < a+2*i) (by omega) p q
    ((fr _ (by rw [mem_walkWrites]; omega)).trans (src.num ⟨i, hi⟩))
    ((fr _ (by rw [mem_walkWrites]; omega)).trans (src.den ⟨i, hi⟩)) h size

#print axioms fetch
#print axioms fetch_run

end CVPRelease.WeighAll
