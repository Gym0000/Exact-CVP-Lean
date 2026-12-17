import ExactCVP.ReleaseHotSetupPrelude

/-!
# Persistent descriptors for the two future calls

These addresses are calculated before the fair draw. All fit in the same
allocation window as the two actual Gram computations. Neither the raw
scale words nor the future list builders are involved in these calculations.
-/
namespace CVPRelease.HotSetup

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis cvpBits)
open ActualTags (queries bitLift)
open TapeRAM (Tape image)
open Edge (ExactRun)

open RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

open WarmClear (leftBase rightBase)
open WarmClear.Caches (leftCache rightCache)

def spanOps : Ops :=
  [.const r[25] 1, .add r[219] r[218] r[201], .add r[26] r[22] r[207],
   .add r[27] r[26] r[26], .add r[27] r[27] r[27], .add r[27] r[27] r[25]]

def sideOps : Ops :=
  [.add r[232] r[219] r[27], .add r[28] r[232] r[27], .add r[233] r[28] r[26]]

def cacheOps : Ops :=
  [.mul r[29] r[201] r[201], .add r[29] r[29] r[201], .add r[29] r[29] r[201],
   .add r[29] r[29] r[201], .add r[29] r[29] r[25], .add r[234] r[233] r[29]]

def describe : Text := .seq (block spanOps) (.seq (block sideOps) (block cacheOps))
def descRegs : Finset ℕ := {25,26,27,28,29,219,232,233,234}

structure Pointers (p F m n : ℕ) (s : Memory) : Prop where
  original : s 217 = (p : ℤ)
  lift : s 218 = (shift F m n : ℤ)
  left : s 219 = (leftBase (shift F m n) n : ℤ)
  right : s 232 = (rightBase (shift F m n) m n : ℤ)
  first : s 233 = (leftCache (shift F m n) m n : ℤ)
  second : s 234 = (rightCache (shift F m n) m n : ℤ)

variable {W : Window} {p F m n : ℕ} {s u : Memory}

theorem Pointers.keep (ptr : Pointers p F m n s)
    (eq : ∀ i : ℕ, 217 ≤ i ∧ i ≤ 219 ∨ 232 ≤ i ∧ i ≤ 234 → u i = s i) :
    Pointers p F m n u :=
  ⟨(eq _ (by decide)).trans ptr.original, (eq _ (by decide)).trans ptr.lift,
    (eq _ (by decide)).trans ptr.left, (eq _ (by decide)).trans ptr.right,
    (eq _ (by decide)).trans ptr.first, (eq _ (by decide)).trans ptr.second⟩

structure Lengths (F m n : ℕ) (s : Memory) : Prop where
  one : s 25 = 1
  left : s 219 = (leftBase (shift F m n) n : ℤ)
  count : s 26 = ((m*n+m : ℕ) : ℤ)
  step : s 27 = ((4*(m*n+m)+1 : ℕ) : ℤ)

theorem span_exact (h : Room W p F m n) (a : Prepared p F m n s)
    (rect : s 22 = ((m*n : ℕ) : ℤ)) :
    ∃ u, ExactRun W (block spanOps) s u 6 {25,26,27,219} ∧ Lengths F m n u := by
  have := h.span
  have := h.low
  have wm : bits (s 207) ≤ (W.env 0).width := by rw [a.regs.count]; exact address_word (by omega)
  have wn : bits (s 201) ≤ (W.env 0).width := by rw [a.regs.len]; exact address_word (by omega)
  have wl : bits (s 218) ≤ (W.env 0).width := by
    rw [a.lift]; exact address_word (by unfold shift; omega)
  have wr : bits (s 22) ≤ (W.env 0).width := by rw [rect]; exact address_word (by omega)
  have wc : bits (s 22+s 207) ≤ (W.env 0).width := by
    rw [rect, a.regs.count, ← Nat.cast_add]; exact address_word (by omega)
  have wd : bits (s 22+s 207+(s 22+s 207)) ≤ (W.env 0).width := by
    simp only [rect, a.regs.count, ← Nat.cast_add]; exact address_word (by omega)
  have wq : bits (s 22+s 207+(s 22+s 207)+(s 22+s 207+(s 22+s 207))) ≤ (W.env 0).width := by
    simp only [rect, a.regs.count, ← Nat.cast_add]; exact address_word (by omega)
  have safe : safeBlock W spanOps s := by
    simp [spanOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands, memoryAddresses,
      Finsupp.update_apply, wm, wn, wl, wr, wc, wd, wq, WarmTargets.one_width]
    omega
  have out : writesIn {25,26,27,219} spanOps s := by
    simp [spanOps, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_, ExactRun.ofBlock _ safe out, ?_⟩
  constructor <;> simp [spanOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, a.lift,
    rect, a.regs.len, a.regs.count, leftBase]
  ring

theorem side_exact (h : Room W p F m n) (v : Lengths F m n s) :
    ∃ u, ExactRun W (block sideOps) s u 3 {28,232,233} ∧
      u 232 = (rightBase (shift F m n) m n : ℤ) ∧
      u 233 = (leftCache (shift F m n) m n : ℤ) := by
  have := h.span
  have := h.low
  have wl : bits (s 219) ≤ (W.env 0).width := by
    rw [v.left]; exact address_word (by unfold leftBase shift; omega)
  have wd : bits (s 27) ≤ (W.env 0).width := by rw [v.step]; exact address_word (by omega)
  have wc : bits (s 26) ≤ (W.env 0).width := by rw [v.count]; exact address_word (by omega)
  have wr : bits (s 219+s 27) ≤ (W.env 0).width := by
    rw [v.left, v.step, ← Nat.cast_add]; exact address_word (by unfold leftBase shift; omega)
  have we : bits (s 219+s 27+s 27) ≤ (W.env 0).width := by
    simp only [v.left, v.step, ← Nat.cast_add]; exact address_word (by unfold leftBase shift; omega)
  have safe : safeBlock W sideOps s := by
    simp [sideOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, wl, wd, wc, wr, we]
    omega
  have out : writesIn {28,232,233} sideOps s := by
    simp [sideOps, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_, ExactRun.ofBlock _ safe out, ?_⟩
  simp [sideOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, v.left, v.step, v.count,
    rightBase, leftCache, WarmClear.limit, WarmClear.after_eq, add_assoc]

theorem cache_exact (h : Room W p F m n) (cols : s 201 = (n : ℤ)) (one : s 25 = 1)
    (start : s 233 = (leftCache (shift F m n) m n : ℤ)) :
    ∃ u, ExactRun W (block cacheOps) s u 6 {29,234} ∧
      u 234 = (rightCache (shift F m n) m n : ℤ) := by
  have := h.span
  have := h.low
  have wn : bits (s 201) ≤ (W.env 0).width := by rw [cols]; exact address_word (by omega)
  have wl : bits (s 233) ≤ (W.env 0).width := by
    rw [start]
    apply address_word
    exact le_trans (Nat.le_add_right _ (CacheRAM.cells n))
      (le_trans (Nat.le_add_right _ (CacheRAM.cells n)) h.top)
  have a : bits (s 201*s 201) ≤ (W.env 0).width := by
    rw [cols, ← Nat.cast_mul]; exact address_word (by omega)
  have b : bits (s 201*s 201+s 201) ≤ (W.env 0).width := by
    simp only [cols, ← Nat.cast_mul, ← Nat.cast_add]; exact address_word (by omega)
  have c : bits (s 201*s 201+s 201+s 201) ≤ (W.env 0).width := by
    simp only [cols, ← Nat.cast_mul, ← Nat.cast_add]; exact address_word (by omega)
  have d : bits (s 201*s 201+s 201+s 201+s 201) ≤ (W.env 0).width := by
    simp only [cols, ← Nat.cast_mul, ← Nat.cast_add]; exact address_word (by omega)
  have e : bits (s 201*s 201+s 201+s 201+s 201+1) ≤ (W.env 0).width := by
    simp only [cols, ← Nat.cast_mul, ← Nat.cast_add, ← Int.natCast_succ]
    exact address_word (by omega)
  have safe : safeBlock W cacheOps s := by
    simp [cacheOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, one, wn, wl, a, b, c, d, e, WarmTargets.one_width]
    omega
  have out : writesIn {29,234} cacheOps s := by
    simp [cacheOps, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_, ExactRun.ofBlock _ safe out, ?_⟩
  simp [cacheOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, start, cols, one,
    rightCache, CacheRAM.cells]
  ring

theorem describe_exact (h : Room W p F m n) (a : Prepared p F m n s)
    (rect : s 22 = ((m*n : ℕ) : ℤ)) :
    ∃ u, ExactRun W describe s u 15 descRegs ∧ Pointers p F m n u ∧
      WarmTargets.Regs u (bases p F m n) n m ∧ u 213 = (shift F m n : ℤ) := by
  obtain ⟨x, first, v⟩ := span_exact h a rect
  obtain ⟨y, middle, r, l⟩ := side_exact h v
  obtain ⟨z, last, endp⟩ := cache_exact h
    (((first.frame.union_trans middle.frame) _ (by decide)).trans a.regs.len)
    ((middle.frame _ (by decide)).trans v.one) l
  have path : ExactRun W describe s z 15 descRegs :=
    (first.enlarge (by decide)).seq ((middle.enlarge (by decide)).seq (last.enlarge (by decide)))
  have fr := path.frame
  exact ⟨z, path,
    ⟨(fr _ (by decide)).trans a.original, (fr _ (by decide)).trans a.lift,
      ((middle.frame.union_trans last.frame) _ (by decide)).trans v.left,
      (last.frame _ (by decide)).trans r, (last.frame _ (by decide)).trans l, endp⟩,
    ⟨a.regs.toArgs.frame fr (by decide) (by decide),
      (fr _ (by decide)).trans a.regs.matrix, (fr _ (by decide)).trans a.regs.target,
      (fr _ (by decide)).trans a.regs.left, (fr _ (by decide)).trans a.regs.right,
      (fr _ (by decide)).trans a.regs.count⟩, (fr _ (by decide)).trans a.free⟩

#print axioms describe
#print axioms describe_exact
end CVPRelease.HotSetup
