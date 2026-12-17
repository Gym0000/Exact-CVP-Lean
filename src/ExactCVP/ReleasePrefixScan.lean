import ExactCVP.Base
import RSA.RAM.Lib.Build.Instructions

/-!
A counted, forward traversal shared by the projection table builders.
The calling convention fixes only three read-only words in the bank 200 through 255.
Registers 20 through 27 lie in the library scratch bank 20 through 199. The compiler
uses cell 256 for control transfers. Cell 257 and the caller's other cells are framed.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Prefix

/-- Two half-open arrays, in either order. Their exclusive ends may equal the limit. -/
structure Layout (w : Window) (p q n : ℕ) : Prop where
  src : 257 < p
  dst : 257 < q
  separated : apart p n q n
  readEnd : p + n ≤ w.hi
  writeEnd : q + n ≤ w.hi

/-- Input base, output base and number of words, all read-only. -/
structure Descriptor (m : Memory) (p q n : ℕ) : Prop where
  src : m 200 = (p : ℤ)
  dst : m 201 = (q : ℤ)
  count : m 202 = (n : ℤ)

/-- Extensional contents of the first `n` consecutive words starting at `p`. -/
def Table (m : Memory) (p n : ℕ) (x : ℕ → ℤ) : Prop :=
  ∀ i < n, m (p+i) = x i

/-- Traversal writes include the branch control cell. -/
def cursorWrites : Finset ℕ := rg 20 5 ∪ {ctl}

/-- A step can use the indirect address and result registers, but cannot move the cursor. -/
def stepWrites (q l : ℕ) : Finset ℕ := (rg 23 5 ∪ {ctl}) ∪ rg q l

/-- Complete write set for a pass with `l` output words. -/
def writes (q l : ℕ) : Finset ℕ := cursorWrites ∪ stepWrites q l

@[simp] theorem mem_cursorWrites {a : ℕ} :
    a ∈ cursorWrites ↔ (20 ≤ a ∧ a < 25) ∨ a = 256 := by
  simp only [cursorWrites, Finset.mem_union, mem_rg, Finset.mem_singleton]
  rfl

@[simp] theorem mem_stepWrites {a q l : ℕ} :
    a ∈ stepWrites q l ↔ (23 ≤ a ∧ a < 28) ∨ a = 256 ∨ (q ≤ a ∧ a < q+l) := by
  simp only [stepWrites, Finset.mem_union, mem_rg, Finset.mem_singleton, or_assoc]
  rfl

@[simp] theorem mem_writes {a q l : ℕ} :
    a ∈ writes q l ↔ (20 ≤ a ∧ a < 28) ∨ a = 256 ∨ (q ≤ a ∧ a < q+l) := by
  simp only [writes, Finset.mem_union, mem_cursorWrites, mem_stepWrites]
  omega

variable {w : Window} {p q n l i j : ℕ} {m u : Memory}

theorem Layout.room (h : Layout w p q n) : ctl < w.hi := by
  change 256 < w.hi
  have := h.src
  have := h.readEnd
  omega

theorem Layout.count (h : Layout w p q n) : n ≤ w.hi := by
  have := h.readEnd
  omega

theorem Layout.readOnly (h : Layout w p q n) (fr : SameOutside (writes q l) m u)
    (a : ℕ) (lo : 200 ≤ a) (hi : a < 256) : u a = m a := by
  have := h.dst
  apply fr
  rw [mem_writes]
  omega

theorem Layout.desc (h : Layout w p q n) (fr : SameOutside (writes q l) m u)
    (d : Descriptor m p q n) : Descriptor u p q n :=
  ⟨(h.readOnly fr 200 le_rfl (by decide)).trans d.src,
    (h.readOnly fr 201 (by decide) (by decide)).trans d.dst,
    (h.readOnly fr 202 (by decide) (by decide)).trans d.count⟩

theorem Layout.source (h : Layout w p q n) (hl : l ≤ n) (fr : SameOutside (writes q l) m u)
    (hi : i < n) : u (p+i) = m (p+i) := by
  apply fr
  rw [mem_writes]
  have := h.src
  have sep := h.separated
  unfold apart at sep
  omega

theorem Table.cursor {x : ℕ → ℤ} (t : Table m q i x) (hq : 257 < q)
    (fr : SameOutside cursorWrites m u) : Table u q i x := by
  intro a ha
  exact (fr _ (by rw [mem_cursorWrites]; omega)).trans (t a ha)

/-- Remaining count, zero-based index and constant increment. -/
structure Cursor (i j : ℕ) (m : Memory) : Prop where
  left : m 20 = (j : ℤ)
  index : m 21 = (i : ℤ)
  one : m 22 = 1

theorem Cursor.frame (c : Cursor i j m) (hq : 257 < q) (fr : SameOutside (stepWrites q l) m u) :
    Cursor i j u :=
  ⟨(fr 20 (by rw [mem_stepWrites]; omega)).trans c.left,
   (fr 21 (by rw [mem_stepWrites]; omega)).trans c.index,
   (fr 22 (by rw [mem_stepWrites]; omega)).trans c.one⟩

/-- Set up count and index without reading scratch. -/
def start : Text :=
  block [.const r[21] 0, .const r[22] 1, .add r[20] r[202] r[21]]

/-- Read input word i into 24 via 23. -/
def fetch : Text :=
  .seq (.atom (.add r[23] r[200] r[21])) (.atom (.load r[24] r[23]))

def advance : Text :=
  block [.add r[21] r[21] r[22], .sub r[20] r[20] r[22]]

/-- The step receives an actual word in register 24. -/
def scan (step : Text) : Text :=
  .seq start (.whilePos r[20] (.seq fetch (.seq step advance)))

theorem start_run (h : Layout w p q n) (d : Descriptor m p q n) :
    Runs w start m 3 cursorWrites (Cursor 0 n) := by
  have hw : 256 < w.hi := h.room
  have wn : addressBits n ≤ (w.env 0).width := address_word h.count
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := address_word (i := 1) (by omega)
  apply Runs.block
  · simp [safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, memoryAddresses,
      operands, Finsupp.update_apply, d.count, wn, w1, show bits (0 : ℤ) = 0 from rfl]
    omega
  · simp [writesIn, Named.Op.lower, Op.writeAddress]
  · constructor <;> simp [evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, d.count]

theorem advance_run (h : Layout w p q n) (eq : i+(j+1) = n) (c : Cursor i (j+1) m) :
    Runs w advance m 2 cursorWrites (Cursor (i+1) j) := by
  have hw : 256 < w.hi := h.room
  have hn := h.count
  have wi : addressBits i ≤ (w.env 0).width := address_word (i := i) (by omega)
  have wj : bits ((j : ℤ)+1) ≤ (w.env 0).width := by
    simpa using address_word (w := w) (i := j+1) (by omega)
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := address_word (i := 1) (by omega)
  apply Runs.block
  · simp [safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, memoryAddresses,
      operands, Finsupp.update_apply, c.index, c.one, c.left, wi, wj, w1]
    omega
  · simp [writesIn, Named.Op.lower, Op.writeAddress]
  · constructor <;> simp [evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      c.index, c.one, c.left]

theorem fetch_run (h : Layout w p q n) (hi : i < n) (d : Descriptor m p q n)
    (c : Cursor i j m) (wide : bits (m (p+i)) ≤ (w.env 0).width) :
    Runs w fetch m 2 cursorWrites (fun u => Cursor i j u ∧ u 24 = m (p+i)) := by
  have hp := h.src
  have top := h.readEnd
  have a := Build.add_run (m := m) r[23] r[200] r[21] h.room (E := cursorWrites)
    (by simp) (by rw [show r[200].val = 200 from rfl, d.src]; exact address_word (by omega))
    (by rw [show r[21].val = 21 from rfl, c.index]; exact address_word (by omega))
  change Build.Trace w _ _ _ (m.update 23 (m 200 + m 21)) 1 at a
  rw [d.src, c.index, ← Nat.cast_add] at a
  let v := m.update 23 ((p+i : ℕ) : ℤ)
  have old : v (p+i) = m (p+i) := by
    simp [v, Finsupp.update_apply, show p+i ≠ 23 by omega]
  have b := Build.load_run (m := v) r[24] r[23] (p+i) h.room (E := cursorWrites)
    (by simp) (by simp [v]) (by omega) (by rwa [old])
  have t := a.seq b
  refine ⟨_, _, t.steps, le_rfl, ⟨?_, ?_⟩, t.frame, t.writes⟩
  · constructor <;> simp [v, Finsupp.update_apply, c.left, c.index, c.one]
  · simp [old]


/-- Cost of a pass including setup, tests, transfers, and the failed final test. -/
def scanCost (n t : ℕ) := 3 + (n * ((2 + (t + 2)) + 3) + 3)

/-- A step invariant must be insensitive to cursor and control writes. -/
def Stable (K : ℕ → Memory → Prop) : Prop :=
  ∀ i m u, SameOutside cursorWrites m u → K i m → K i u

/-- A traversal starts with arbitrary scratch. The invariant tracks the processed
prefix, while the machine counts down. Each step reads the original source word
even after all preceding output writes. -/
theorem scan_run {x : ℕ → ℤ} {step : Text} {t : ℕ} {K : ℕ → Memory → Prop}
    (h : Layout w p q n) (hl : l ≤ n) (d : Descriptor m p q n)
    (source : Table m p n x) (wide : ∀ i < n, bits (x i) ≤ (w.env 0).width)
    (init : K 0 m) (stable : Stable K)
    (round : ∀ i < n, ∀ v : Memory, v 201 = (q : ℤ) → v 21 = (i : ℤ) → v 24 = x i →
      K i v → Runs w step v t (stepWrites q l) (K (i+1))) :
    Runs w (scan step) m (scanCost n t) (writes q l) (fun u => Cursor n 0 u ∧ K n u) := by
  let E := writes q l
  have sub : cursorWrites ⊆ E := Finset.subset_union_left
  have sub' : stepWrites q l ⊆ E := Finset.subset_union_right
  have ctrl : ctl ∈ cursorWrites := mem_cursorWrites.mpr (.inr rfl)
  let I : ℕ → Memory → Prop := fun j v =>
    ∃ i, i + j = n ∧ Cursor i j v ∧ SameOutside E m v ∧ K i v
  have beginRun : Runs w start m 3 E (I n) := by
    apply (start_run h d).mono sub le_rfl
    exact fun v f c => ⟨0, Nat.zero_add _, c, f.mono sub, stable 0 _ _ f init⟩
  apply beginRun.seq_same
  intro v _ hv
  suffices loop : Runs w (.whilePos r[20] (.seq fetch (.seq step advance))) v
      (n * ((2 + (t + 2)) + 3) + 3) E (I 0) by
    apply loop.result
    rintro a _ ⟨i, eq, c, _, k⟩
    have : i = n := by omega
    subst i
    exact ⟨c, k⟩
  refine Runs.countdown (I := I) h.room (sub ctrl) h.count hv ?_ ?_ ?_
  · rintro j a ⟨i, _, c, _⟩
    exact c.left
  · rintro j a ⟨i, eq, c, f, k⟩
    have fc := (SameOutside.refl cursorWrites a).update ctrl 1
    refine ⟨i, eq, ?_, f.update (sub ctrl) 1, stable _ _ _ fc k⟩
    constructor <;> simp [Finsupp.update_apply, show ctl = 256 from rfl, c.left, c.index, c.one]
  · rintro j a _ ⟨i, eq, c, f, k⟩
    have hi : i < n := by omega
    have value := (h.source hl f hi).trans (source i hi)
    have load : Runs w fetch a 2 E
        (fun b => Cursor i (j+1) b ∧ b 24 = x i ∧ SameOutside E m b ∧ K i b) := by
      apply (fetch_run h hi (h.desc f d) c (by rw [value]; exact wide i hi)).mono sub le_rfl
      exact fun b g out => ⟨out.1, out.2.trans value, f.trans (g.mono sub), stable i _ _ g k⟩
    apply load.seq_same
    rintro b _ ⟨cb, xb, fb, kb⟩
    have act : Runs w step b t E
        (fun z => Cursor i (j+1) z ∧ SameOutside E m z ∧ K (i+1) z) := by
      apply (round i hi b (h.desc fb d).dst cb.index xb kb).mono sub' le_rfl
      exact fun z g kz => ⟨cb.frame h.dst g, fb.trans (g.mono sub'), kz⟩
    apply act.seq_same
    rintro z _ ⟨cz, fz, kz⟩
    apply (advance_run h eq cz).mono sub le_rfl
    exact fun y g cy => ⟨i+1, by omega, cy, fz.trans (g.mono sub), stable _ _ _ g kz⟩

end CVPRelease.Prefix
