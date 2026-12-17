import ExactCVP.ReleaseGramRAMPlaced

/-!
# A contiguous batch using one copy of the column projection

The additional input 216 counts the pairs of columns, including the target
when present. Registers 212 and 213 start at the first pair. They are
advanced to the exclusive ends, then decremented by m before each call.
Thus even a zero-length batch restores both pointers.
-/

namespace CVPRelease.GramRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open GramCore (Column dot blend project)
open Edge (ExactRun Fits RowAt)
open LinftySVP.Algorithm renaming bits → ramBits, addressBits → addrBits, Memory → Mem,
  Program → Prog, State → RamState, run → ramRun
open GramCore (Data)
open Edge (TableAt FitsTable)

open RSA.Machine.Primitives

def seekOps : Ops :=
  [.const ⟨25, by decide⟩ 1,
   .mul ⟨26, by decide⟩ ⟨216, by decide⟩ ⟨25, by decide⟩,
   .mul ⟨27, by decide⟩ ⟨26, by decide⟩ ⟨210, by decide⟩,
   .add ⟨212, by decide⟩ ⟨212, by decide⟩ ⟨27, by decide⟩,
   .add ⟨213, by decide⟩ ⟨213, by decide⟩ ⟨27, by decide⟩]

def backOps : Ops :=
  [.sub ⟨26, by decide⟩ ⟨26, by decide⟩ ⟨25, by decide⟩,
   .sub ⟨212, by decide⟩ ⟨212, by decide⟩ ⟨210, by decide⟩,
   .sub ⟨213, by decide⟩ ⟨213, by decide⟩ ⟨210, by decide⟩]

def batchBody : Text := .seq (block backOps) projectText
def batchText : Text := .seq (block seekOps) (.whilePos ⟨26, by decide⟩ batchBody)
def batchProgram := code batchText

theorem batch_clean : coinFree (lowered batchText) = true := rfl
theorem batch_size : (lowered batchText).size = 45 := rfl

def batchTicks (m n : ℕ) := 5 + (n * ((3 + projectTicks m) + 3) + 3)

theorem batch_rate (m n : ℕ) :
    batchTicks m n = n*(23*m+17)+8 ∧ batchTicks m n ≤ 23*((m+1)*n+1) := by
  rw [batchTicks, (tick_counts m).2.2.1]
  constructor
  · ring
  · nlinarith

def cursorWrites : Finset ℕ := {25, 26, 27, 212, 213}
def batchLocal := cursorWrites ∪ dotWrites
def batchWrites (r m n : ℕ) := batchLocal ∪ rg r (n*m)

theorem mem_cursorWrites {a : ℕ} :
    a ∈ cursorWrites ↔ a = 25 ∨ a = 26 ∨ a = 27 ∨ a = 212 ∨ a = 213 := by
  simp only [cursorWrites, Finset.mem_insert, Finset.mem_singleton]

theorem mem_batchLocal {a : ℕ} :
    a ∈ batchLocal ↔ (20 ≤ a ∧ a < 28) ∨ a = 212 ∨ a = 213 ∨ a = 220 ∨ a = 256 := by
  rw [batchLocal, Finset.mem_union, mem_cursorWrites, mem_dotWrites]
  omega

theorem mem_batchWrites {a r m n : ℕ} :
    a ∈ batchWrites r m n ↔
    ((20 ≤ a ∧ a < 28) ∨ a = 212 ∨ a = 213 ∨ a = 220 ∨ a = 256) ∨
      (r ≤ a ∧ a < r+n*m) := by
  rw [batchWrites, Finset.mem_union, mem_batchLocal, mem_rg]

theorem col_sub (q m : ℕ) {n : ℕ} (i : Fin n) : rg (q+i.val*m) m ⊆ rg q (n*m) := by
  intro a h
  have := Edge.row_end i m
  rw [mem_rg] at h ⊢
  omega

theorem project_sub_batch (r m : ℕ) {n : ℕ} (i : Fin n) :
    projectWrites (r+i.val*m) m ⊆ batchWrites r m n :=
  Finset.union_subset_union Finset.subset_union_right (col_sub r m i)

theorem cursor_sub_batch (r m n : ℕ) : cursorWrites ⊆ batchWrites r m n :=
  Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left

variable {W : Window} {s u : Mem} {p q r m n w k : ℕ} {v : Column m}
  {X Y : Data m n} {d e : ℤ}

/-- n is an address-sized loop counter also when m is zero. -/
structure BatchLayout (W : Window) (p q r m n : ℕ) : Prop where
  pLow : 257 < p
  qLow : 257 < q
  rLow : 257 < r
  pEnd : p+m ≤ W.hi
  qEnd : q+n*m ≤ W.hi
  rEnd : r+n*m ≤ W.hi
  count : n ≤ W.hi
  pivotFree : Disjoint (rg p m) (rg r (n*m))
  originalsFree : Disjoint (rg q (n*m)) (rg r (n*m))

theorem BatchLayout.dim (h : BatchLayout W p q r m n) : m ≤ W.hi :=
  (Nat.le_add_left ..).trans h.pEnd

theorem BatchLayout.room (h : BatchLayout W p q r m n) : 256 < W.hi := by
  have := h.pLow
  have := h.pEnd
  omega

theorem BatchLayout.col (h : BatchLayout W p q r m n) (i : Fin n) :
    Layout W p (q+i.val*m) (r+i.val*m) m := by
  have qe := h.qEnd
  have re := h.rEnd
  have := Edge.row_end i m
  exact ⟨⟨h.pLow, h.qLow.trans_le (Nat.le_add_right ..), h.pEnd, by omega⟩,
    h.rLow.trans_le (Nat.le_add_right ..), by omega, h.pivotFree.mono_right (col_sub r m i),
    h.originalsFree.mono (col_sub q m i) (col_sub r m i)⟩

theorem BatchLayout.reg (h : BatchLayout W p q r m n) (a : ℕ)
    (lo : 210 ≤ a) (hi : a ≤ 219) (left : a ≠ 212) (right : a ≠ 213) :
    a ∉ batchWrites r m n := by
  have := h.rLow
  rw [mem_batchWrites]
  omega

#print axioms batchProgram
#print axioms batchTicks
#print axioms BatchLayout.col

end CVPRelease.GramRAM
