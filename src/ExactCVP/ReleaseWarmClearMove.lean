import ExactCVP.ReleaseWarmTargets
import ExactCVP.ReleaseDenomRAM
import ExactCVP.ReleaseGramRebase
import ExactCVP.ReleaseWarm

/-!
# Moving words into a growing allocation

The output index counts down. For a matrix, the remainder selects the
source row and the quotient selects the column. With both parameters set
to one this is an ordinary linear copy. Subtracting one during the tape
copy turns the physical tags into integer coefficients.
-/

namespace CVPRelease.WarmClear

open LinftySVP.Algorithm (Memory bits addressBits State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun RowAt TableAt)
open Spec (Basis fractions rows)
open ActualTags (queries bitLift)

def startOps : Ops := [.const r[35] 1, .mul r[30] r[39] r[35]]

def indexOps : Ops :=
  [.sub r[30] r[30] r[35],
   .emod r[36] r[30] r[32], .mul r[36] r[36] r[33],
   .ediv r[37] r[30] r[32], .add r[36] r[36] r[37],
   .add r[36] r[31] r[36], .add r[37] r[213] r[30]]

def transferOps : Ops :=
  [.load r[38] r[36], .sub r[38] r[38] r[34], .store r[37] r[38]]

def advanceOps : Ops := [.add r[213] r[213] r[39]]

def moveBody : Text := .seq (block indexOps) (block transferOps)
def move : Text :=
  .seq (block startOps) (.seq (.whilePos r[30] moveBody) (block advanceOps))

def moveTicks (l : ℕ) := 2 + (l * (10+3) + 3 + 1)

def offset (a b i : ℕ) := i % a * b + i / a

def localRegs : Finset ℕ := {30,35,36,37,38,256}
def moving (p l : ℕ) := localRegs ∪ rg p l
def moved (p l : ℕ) := insert 213 (moving p l)

theorem mem_local {i : ℕ} :
    i ∈ localRegs ↔ i = 30 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 256 := by
  simp only [localRegs, Finset.mem_insert, Finset.mem_singleton]

variable {W : Window} {s u : Memory} {a b p q l k : ℕ} {d : ℤ} {x : Fin l → ℤ}

structure MoveArgs (p q l a b : ℕ) (d : ℤ) (s : Memory) : Prop where
  next : s 213 = (p : ℤ)
  src : s 31 = (q : ℤ)
  rows : s 32 = (a : ℤ)
  cols : s 33 = (b : ℤ)
  bias : s 34 = d
  len : s 39 = (l : ℤ)

/-- All reads precede the new allocation in memory. The bound on each
effective source address is checked independently of the stored word. -/
structure MoveSpace (W : Window) (p q l a b : ℕ) (d : ℤ) : Prop where
  low : 257 < q
  before : q ≤ p
  top : p+l ≤ W.hi
  rows : a ≤ W.hi
  cols : b ≤ W.hi
  bias : bits d ≤ (W.env 0).width
  read : ∀ i : Fin l, q + offset a b i.val < p

structure Source (W : Window) (q a b : ℕ) (d : ℤ) (x : Fin l → ℤ) (s : Memory) : Prop where
  value : ∀ i, s (q + offset a b i.val) - d = x i
  small : ∀ i : Fin l, bits (s (q + offset a b i.val)) ≤ (W.env 0).width
  result : ∀ i, bits (x i) ≤ (W.env 0).width

theorem start_exact (room : 256 < W.hi) (len : l ≤ W.hi) (count : s 39 = (l : ℤ)) :
    ∃ u, ExactRun W (block startOps) s u 2 localRegs ∧ u 35 = 1 ∧ u 30 = (l : ℤ) := by
  have wl : addressBits l ≤ (W.env 0).width := address_word len
  have safe : safeBlock W startOps s := by
    simp [startOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, count, wl, WarmTargets.one_width]
    omega
  have wr : writesIn localRegs startOps s := by
    simp [startOps, writesIn, Named.Op.lower, writeAddress, mem_local]
  refine ⟨_, ExactRun.ofBlock startOps safe wr, ?_, ?_⟩ <;>
    simp [startOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, count]

theorem index_exact (space : MoveSpace W p q l a b d) (args : MoveArgs p q l a b d s)
    (i : Fin l) (one : s 35 = 1) (cnt : s 30 = ((i.val+1 : ℕ) : ℤ)) :
    ∃ u, ExactRun W (block indexOps) s u 7 localRegs ∧
      u 30 = (i.val : ℤ) ∧ u 35 = 1 ∧
      u 36 = ((q + offset a b i.val : ℕ) : ℤ) ∧ u 37 = ((p + i.val : ℕ) : ℤ) := by
  have low := space.low
  have top := space.top
  have h := space.read i
  have before := space.before
  have partle := Nat.le_add_right (i.val % a * b) (i.val / a)
  have divle := Nat.le_add_left (i.val / a) (i.val % a * b)
  unfold offset at h
  have wa : addressBits a ≤ (W.env 0).width := address_word space.rows
  have wb : addressBits b ≤ (W.env 0).width := address_word space.cols
  have wp : addressBits p ≤ (W.env 0).width := address_word (i := p) (by omega)
  have wq : addressBits q ≤ (W.env 0).width := address_word (i := q) (by omega)
  have wi : addressBits i.val ≤ (W.env 0).width := address_word (i := i.val) (by omega)
  have wc : bits ((i.val : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word (by omega)
  have wr : addressBits (i.val % a) ≤ (W.env 0).width :=
    address_word ((Nat.mod_le ..).trans (by omega))
  have wm : addressBits (i.val % a * b) ≤ (W.env 0).width :=
    address_word (i := i.val % a * b) (by omega)
  have wj : addressBits (i.val / a) ≤ (W.env 0).width :=
    address_word (i := i.val / a) (by omega)
  have wo : addressBits (i.val % a * b + i.val / a) ≤ (W.env 0).width :=
    address_word (i := i.val % a * b + i.val / a) (by omega)
  change bits ((i.val % a : ℕ) : ℤ) ≤ _ at wr
  change bits ((i.val % a * b : ℕ) : ℤ) ≤ _ at wm
  change bits ((i.val / a : ℕ) : ℤ) ≤ _ at wj
  change bits ((i.val % a * b + i.val / a : ℕ) : ℤ) ≤ _ at wo
  simp only [Nat.cast_add, Nat.cast_mul, Int.natCast_emod, Int.natCast_ediv] at wr wm wj wo
  have safe : safeBlock W indexOps s := by
    simp [indexOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, one, cnt, args.src, args.next, args.rows, args.cols,
      wa, wb, wp, wq, wi, wc, wr, wm, wj, wo, WarmTargets.one_width]
    omega
  have writes : writesIn localRegs indexOps s := by
    simp [indexOps, writesIn, Named.Op.lower, writeAddress, mem_local]
  refine ⟨_, ExactRun.ofBlock indexOps safe writes, ?_, ?_, ?_, ?_⟩ <;>
    simp [indexOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, one, cnt,
      args.src, args.next, args.rows, args.cols, offset, Int.natCast_emod, Int.natCast_ediv]

theorem transfer_exact {r t : ℕ} {v : ℤ}
    (lo : 257 < r) (lt : r < t) (top : t < W.hi)
    (src : s 36 = (r : ℤ)) (dst : s 37 = (t : ℤ)) (bias : s 34 = d)
    (wd : bits d ≤ (W.env 0).width) (word : bits (s r) ≤ (W.env 0).width)
    (out : s r - d = v) (wv : bits v ≤ (W.env 0).width) :
    ∃ u, ExactRun W (block transferOps) s u 3 {38,t} ∧ u t = v := by
  have wr : addressBits r ≤ (W.env 0).width := address_word (by omega)
  have wt : addressBits t ≤ (W.env 0).width := address_word top.le
  have safe : safeBlock W transferOps s := by
    simp [transferOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, src, dst, bias, wr, wt, wd, word, out, wv]
    omega
  have writes : writesIn {38,t} transferOps s := by
    simp [transferOps, writesIn, Named.Op.lower, writeAddress, eval, Finsupp.update_apply, dst]
  refine ⟨_, ExactRun.ofBlock transferOps safe writes, ?_⟩
  simp [transferOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, src, dst, bias, out]

theorem advance_exact (low : 257 < p) (top : p+l ≤ W.hi)
    (next : s 213 = (p : ℤ)) (len : s 39 = (l : ℤ)) :
    ∃ u, ExactRun W (block advanceOps) s u 1 {213} ∧ u 213 = ((p+l : ℕ) : ℤ) := by
  have wp : addressBits p ≤ (W.env 0).width := address_word (i := p) (by omega)
  have wl : addressBits l ≤ (W.env 0).width := address_word (i := l) (by omega)
  have safe : safeBlock W advanceOps s := by
    simp [advanceOps, safeBlock, safeOp, Named.Op.lower, instruction, operands,
      memoryAddresses, next, len, wp, wl]
    omega
  have writes : writesIn {213} advanceOps s := by
    simp [advanceOps, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_, ExactRun.ofBlock advanceOps safe writes, ?_⟩
  simp [advanceOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, next, len]

#print axioms move
#print axioms index_exact
#print axioms transfer_exact

end CVPRelease.WarmClear
