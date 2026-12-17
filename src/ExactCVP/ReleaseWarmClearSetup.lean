import ExactCVP.ReleaseWarmClearLoop

/-! # Three physical calling conventions for the same transfer loop -/

namespace CVPRelease.WarmClear

open LinftySVP.Algorithm (Memory bits addressBits State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun RowAt TableAt)
open Spec (Basis fractions rows)
open ActualTags (queries bitLift)

def initBank := rg 30 10
def scanBank := initBank ∪ {213,256}
def scanWrites (p e : ℕ) := scanBank ∪ Finset.Ico p e

theorem mem_scan {i p e : ℕ} : i ∈ scanWrites p e ↔
    ((30 ≤ i ∧ i < 40) ∨ i = 213 ∨ i = 256) ∨ (p ≤ i ∧ i < e) := by
  simp only [scanWrites, scanBank, initBank, Finset.mem_union, mem_rg, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_Ico]

/-- A linear copy uses a length and an exclusive source end, both already in registers. -/
def copyOps (e l : Fin 256) : Ops :=
  [.sub r[31] e l, .const r[32] 1, .const r[33] 1, .const r[34] 0, .mul r[39] l r[32]]

def shiftOps : Ops :=
  [.const r[32] 1, .const r[33] 1, .const r[34] 1,
   .mul r[31] r[200] r[32], .mul r[39] r[201] r[32]]

def transposeOps : Ops :=
  [.const r[34] 0, .add r[31] r[212] r[34], .add r[39] r[40] r[34],
   .add r[32] r[209] r[34], .add r[33] r[201] r[34]]

def copy (e l : Fin 256) : Text := .seq (block (copyOps e l)) move
def shift : Text := .seq (block shiftOps) move
def transpose : Text := .seq (block transposeOps) move

def scanTicks (l : ℕ) := 5 + moveTicks l

variable {W : Window} {s u : Memory} {p q m n a b l : ℕ} {d : ℤ} {x : Fin l → ℤ}
  {e r : Fin 256}

theorem copy_setup (low : 257 < q) (sep : q+l ≤ p) (hi : p ≤ W.hi)
    (ends : s e.val = ((q+l : ℕ) : ℤ)) (len : s r.val = (l : ℤ)) (hr : 40 ≤ r.val)
    (next : s 213 = (p : ℤ)) :
    ∃ u, ExactRun W (block (copyOps e r)) s u 5 initBank ∧ MoveArgs p q l 1 1 0 u := by
  have wl : addressBits l ≤ (W.env 0).width := address_word (i := l) (by omega)
  have we : bits (s e.val) ≤ (W.env 0).width := by rw [ends]; exact address_word (by omega)
  have ne₁ : r.val ≠ 31 := by omega
  have ne₂ : r.val ≠ 32 := by omega
  have ne₃ : r.val ≠ 33 := by omega
  have ne₄ : r.val ≠ 34 := by omega
  have safe : safeBlock W (copyOps e r) s := by
    simp [copyOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, ne₁, ne₂, ne₃, ne₄, we, len, wl, WarmTargets.one_width]
    omega
  have writes : writesIn initBank (copyOps e r) s := by
    simp [copyOps, writesIn, Named.Op.lower, writeAddress, initBank, mem_rg]
  refine ⟨_, ExactRun.ofBlock _ safe writes, ?_⟩
  constructor <;> simp [copyOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
    ends, len, next, ne₁, ne₂, ne₃, ne₄]

theorem shift_setup (low : 257 < q) (sep : q+n ≤ p) (hi : p ≤ W.hi)
    (tape : TapeRAM.Args s q n) (next : s 213 = (p : ℤ)) :
    ∃ u, ExactRun W (block shiftOps) s u 5 initBank ∧ MoveArgs p q n 1 1 1 u := by
  have wn : addressBits n ≤ (W.env 0).width := address_word (i := n) (by omega)
  have wq : addressBits q ≤ (W.env 0).width := address_word (i := q) (by omega)
  have safe : safeBlock W shiftOps s := by
    simp [shiftOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, tape.base, tape.len, wq, wn, WarmTargets.one_width]
    omega
  have writes : writesIn initBank shiftOps s := by
    simp [shiftOps, writesIn, Named.Op.lower, writeAddress, initBank, mem_rg]
  refine ⟨_, ExactRun.ofBlock _ safe writes, ?_⟩
  constructor <;> simp [shiftOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
    tape.base, tape.len, next]

theorem transpose_setup (low : 257 < q) (sep : q+m*n ≤ p) (hi : p ≤ W.hi)
    (hm : m ≤ W.hi) (hn : n ≤ W.hi)
    (src : s 212 = (q : ℤ)) (rect : s 40 = ((m*n : ℕ) : ℤ))
    (height : s 209 = (m : ℤ)) (cols : s 201 = (n : ℤ)) (next : s 213 = (p : ℤ)) :
    ∃ u, ExactRun W (block transposeOps) s u 5 initBank ∧ MoveArgs p q (n*m) m n 0 u := by
  have wm : addressBits m ≤ (W.env 0).width := address_word hm
  have wn : addressBits n ≤ (W.env 0).width := address_word hn
  have wq : addressBits q ≤ (W.env 0).width := address_word (i := q) (by omega)
  have wr : bits (s 40) ≤ (W.env 0).width := by rw [rect]; exact address_word (by omega)
  have safe : safeBlock W transposeOps s := by
    simp [transposeOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, src, height, cols, wq, wm, wn, wr]
    omega
  have writes : writesIn initBank transposeOps s := by
    simp [transposeOps, writesIn, Named.Op.lower, writeAddress, initBank, mem_rg]
  refine ⟨_, ExactRun.ofBlock _ safe writes, ?_⟩
  constructor <;> simp [transposeOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
    src, height, cols, rect, next, mul_comm]

theorem scan_exact {ops : Ops} (space : MoveSpace W p q l a b d)
    (src : Source W q a b d x s)
    (setup : ∃ v, ExactRun W (block ops) s v 5 initBank ∧ MoveArgs p q l a b d v) :
    ∃ u, ExactRun W (.seq (block ops) move) s u (scanTicks l) (scanWrites p (p+l)) ∧
      u 213 = ((p+l : ℕ) : ℤ) ∧ RowAt u p x := by
  obtain ⟨v, head, args⟩ := setup
  have low := space.low
  have keep (i : Fin l) : v (q + offset a b i.val) = s (q + offset a b i.val) :=
    head.frame _ (by rw [initBank, mem_rg]; omega)
  have data : Source W q a b d x v := ⟨fun i => by rw [keep]; exact src.value i,
    fun i => by rw [keep]; exact src.small i, src.result⟩
  obtain ⟨u, path, next, words⟩ := move_exact space args data
  have sub : moved p l ⊆ scanWrites p (p+l) := by
    intro i hi
    rw [moved, Finset.mem_insert, moving, Finset.mem_union, mem_local, mem_rg] at hi
    rw [mem_scan]
    omega
  exact ⟨u, (head.enlarge (Finset.Subset.trans Finset.subset_union_left
    Finset.subset_union_left)).seq (path.enlarge sub), next, words⟩

theorem linear_space (low : 257 < q) (sep : q+l ≤ p) (hi : p+l ≤ W.hi)
    (wd : bits d ≤ (W.env 0).width) : MoveSpace W p q l 1 1 d := by
  refine ⟨low, by omega, hi, by omega, by omega, wd, fun i => ?_⟩
  simp [offset]
  omega

theorem shift_exact {w : Fin n → Bool} (low : 257 < q) (sep : q+n ≤ p) (hi : p+n ≤ W.hi)
    (tape : TapeRAM.Args s q n) (data : TapeRAM.Resident s q w) (next : s 213 = (p : ℤ)) :
    ∃ u, ExactRun W shift s u (scanTicks n) (scanWrites p (p+n)) ∧
      u 213 = ((p+n : ℕ) : ℤ) ∧ RowAt u p (bitLift w) := by
  refine scan_exact (linear_space (d := 1) low sep hi (WarmTargets.one_width W)) ?_
    (shift_setup low sep (by omega) tape next)
  refine ⟨fun i => ?_, fun i => ?_, fun i =>
    (WarmTargets.digit_bits w i).trans (WarmTargets.one_width W)⟩
  · simpa [offset, Nat.mod_one, data i] using WarmTargets.decode w i
  · simp [offset, Nat.mod_one, data i, Writer.word_tag]

#print axioms shift
#print axioms transpose
#print axioms shift_exact

end CVPRelease.WarmClear
