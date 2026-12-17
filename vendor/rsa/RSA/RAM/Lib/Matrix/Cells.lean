module

public import RSA.RAM.Lib.Matrix.Schedule

/-! Contiguous word slices and a write-as-you-go traversal. Only the prefix
already visited is part of the output invariant. -/

@[expose] public section

namespace RSA.RAM.Lib.Matrix

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main
open RSA.Machine.Primitives Compose

def Slot.input (i : Fin s) : Slot s := ⟨.input i, 0⟩
def Slot.output (s : ℕ) : Slot s := ⟨.output, 0⟩
def Slot.work (s : ℕ) : Slot s := ⟨.work, 0⟩

@[simp] theorem Slot.shift_port (a : Slot s) (i : ℕ) : (a.shift i).port = a.port := rfl
@[simp] theorem Slot.shift_off (a : Slot s) (i : ℕ) : (a.shift i).off = a.off+i := rfl
@[simp] theorem Slot.shift_zero (a : Slot s) : a.shift 0 = a := by cases a; simp [Slot.shift]
theorem Slot.shift_shift (a : Slot s) (i j : ℕ) : (a.shift i).shift j = a.shift (i+j) := by
  simp only [shift, Nat.add_assoc]

def Slot.span (a : Slot s) (n : ℕ) : Set (Slot s) :=
  {b | b.port = a.port ∧ a.off ≤ b.off ∧ b.off < a.off+n}

@[simp] theorem Slot.mem_span {a b : Slot s} {n : ℕ} :
    b ∈ a.span n ↔ b.port = a.port ∧ a.off ≤ b.off ∧ b.off < a.off+n := Iff.rfl

theorem Slot.shift_in_span (a : Slot s) {n i : ℕ} (hi : i < n) : a.shift i ∈ a.span n :=
  ⟨rfl, Nat.le_add_right .., Nat.add_lt_add_left hi _⟩

theorem Slot.span_sub {a : Slot s} {i n m : ℕ} (h : i+n ≤ m) : (a.shift i).span n ⊆ a.span m := by
  intro b hb
  simp only [mem_span, shift_port, shift_off] at hb ⊢
  exact ⟨hb.1, by omega, by omega⟩

theorem Slot.span_mono {a : Slot s} {n m : ℕ} (h : n ≤ m) : a.span n ⊆ a.span m := by
  simpa only [Slot.shift_zero] using (span_sub (a := a) (i := 0) (by simpa only [Nat.zero_add] using h))

theorem Slot.span_disjoint {a b : Slot s} {n m : ℕ}
    (apart : a.port ≠ b.port ∨ a.off+n ≤ b.off ∨ b.off+m ≤ a.off) :
    Disjoint (a.span n) (b.span m) := by
  rw [Set.disjoint_left]
  simp only [mem_span]
  rintro x ⟨xp, lo, hi⟩ ⟨yp, lo', hi'⟩
  rcases apart with ne | before | after
  · exact ne (xp.symm.trans yp)
  · omega
  · omega

theorem Layout.valid_of_span {l : Layout s} {a b : Slot s} {n : ℕ}
    (hb : b ∈ a.span n) (size : a.off+n ≤ l.len a.port) : l.valid b := by
  obtain ⟨p, _, high⟩ := hb
  change b.off < l.len b.port
  rw [p]
  omega

def cell (a : Slot s) (stride i : ℕ) : Slot s := a.shift (stride*i)

def CellAt (σ : Store s) (a : Slot s) {stride : ℕ} (words : Fin stride → ℤ) : Prop :=
  ∀ j : Fin stride, σ (a.shift j.val) = words j

theorem CellAt.frame {σ τ : Store s} {a : Slot s} {stride : ℕ} {words : Fin stride → ℤ}
    {F : Set (Slot s)} (h : CellAt σ a words) (fr : Kept F σ τ)
    (apart : Disjoint F (a.span stride)) : CellAt τ a words := by
  intro j
  exact (fr _ (fun hz => Set.disjoint_left.mp apart hz (a.shift_in_span j.isLt))).trans (h j)

theorem cell_span_subset {a : Slot s} {n stride : ℕ} (i : Fin n) :
    (cell a stride i.val).span stride ⊆ a.span (stride*n) :=
  Slot.span_sub (by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ i.isLt)

theorem cell_span_disjoint {a : Slot s} {stride i j : ℕ} (h : i < j) :
    Disjoint ((cell a stride i).span stride) ((cell a stride j).span stride) := by
  apply Slot.span_disjoint
  refine Or.inr (Or.inl ?_)
  simp only [cell, Slot.shift_off, Nat.add_assoc, ← Nat.mul_succ]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _

def fillText (a : Slot s) (n stride : ℕ) (body : Fin n → Slot s → Text) : Text :=
  forText n fun i => body i (cell a stride i.val)

end RSA.RAM.Lib.Matrix
