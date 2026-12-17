import ExactCVP.ReleaseGramRAMStageCode

/-! # The target is the last column in both physical arrays -/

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
open GramCore (Table step)

variable {W : Window} {s u : Mem} {p q m n w k : ℕ} {A : Data m n} {t : Column m}
  {T : Table m n}

def column (A : Data m n) (t : Column m) (j : ℕ) : Column m :=
  if h : j < n then A ⟨j,h⟩ else t

def remaining (A : Data m n) (t : Column m) (i : Fin n) : Data m (n-i.val) :=
  fun j => column A t (i.val+1+j.val)

def Packed (s : Mem) (p : ℕ) (A : Data m n) (t : Column m) : Prop :=
  ∀ j ≤ n, RowAt s (p+j*m) (column A t j)

def Small (w : ℕ) (A : Data m n) (t : Column m) : Prop :=
  FitsTable w A ∧ Fits w t

def ScaleFits (w : ℕ) (T : Table m n) : Prop :=
  ramBits T.denom ≤ w ∧ Small w T.cols T.target

theorem Small.col (h : Small w A t) (j : ℕ) : Fits w (column A t j) := by
  unfold column
  split
  · exact h.1 _
  · exact h.2

theorem Small.rest (h : Small w A t) (i : Fin n) : FitsTable w (remaining A t i) :=
  fun j => h.col (i.val+1+j.val)

theorem Packed.col (h : Packed s p A t) (i : Fin n) : RowAt s (p+i.val*m) (A i) := by
  simpa only [column, dite_eq_left i.isLt] using h i.val i.isLt.le

theorem Packed.target (h : Packed s p A t) : RowAt s (p+n*m) t := by
  simpa [column] using h n le_rfl

theorem packed_iff : Packed s p A t ↔ TableAt s p A ∧ RowAt s (p+n*m) t := by
  constructor
  · exact fun h => ⟨h.col, h.target⟩
  · rintro ⟨data,last⟩ j hj
    rcases hj.eq_or_lt with eq | lt
    · subst j; simpa [column] using last
    · simpa only [column, dite_eq_left lt] using data ⟨j,lt⟩

theorem Packed.rest (h : Packed s p A t) (i : Fin n) :
    TableAt s (p+(i.val+1)*m) (remaining A t i) := by
  intro j
  rw [Nat.add_assoc, ← Nat.add_mul]
  exact h _ (by omega)

theorem Packed.low (h : Packed s p A t) (hp : 257 < p)
    (fr : SameOutside stageLocal s u) : Packed u p A t :=
  fun j hj a => (fr _ (by rw [mem_stageLocal]; omega)).trans (h j hj a)

theorem Packed.original (h : Packed s q A t) (lay : GramLayout W p q m n) (i : Fin n)
    (fr : SameOutside (stageWrites (p+(i.val+1)*m) m (n-i.val)) s u) : Packed u q A t := by
  intro j hj a
  have hq := lay.qLow
  have addr : q+j*m+a.val ∈ rg q ((n+1)*m) := Edge.row_mem q (⟨j, by omega⟩ : Fin (n+1)) a
  have sep := Finset.disjoint_left.mp lay.sep addr
  refine (fr _ ?_).trans (h j hj a)
  rw [stageWrites, Finset.mem_union, mem_stageLocal]
  rintro (bad | bad)
  · omega
  · exact sep (cut_sub p m i bad)

theorem step_column (A : Data m n) (t : Column m) (i : Fin n) (T : Table m n) (j : ℕ) :
    column (step A t i T).cols (step A t i T).target j =
      if i.val < j then project T.denom (dot (T.cols i) (A i)) (T.cols i)
        (column A t j) (column T.cols T.target j) else column T.cols T.target j := by
  by_cases lt : j < n
  · simp only [GramCore.step, column, dite_eq_left lt, Fin.lt_def]
  · have gt : i.val < j := by omega
    simp only [GramCore.step, column, dite_eq_right lt, ite_eq_left gt]

/-- Reassemble all frozen columns and the freshly updated suffix. This
includes the case where the target is the sole updated column. -/
theorem reassemble (i : Fin n) (hp : 257 < p) (old : Packed s p T.cols T.target)
    (fr : SameOutside (stageWrites (p+(i.val+1)*m) m (n-i.val)) s u)
    (out : TableAt u (p+(i.val+1)*m)
      (projections T.denom (dot (T.cols i) (A i)) (T.cols i)
        (remaining A t i) (remaining T.cols T.target i))) :
    Packed u p (step A t i T).cols (step A t i T).target := by
  intro j hj
  rw [step_column]
  split
  next gt =>
    let a : Fin (n-i.val) := ⟨j-(i.val+1), by omega⟩
    have index : i.val+1+a.val = j := by dsimp [a]; omega
    have put := out a
    rw [Nat.add_assoc, ← Nat.add_mul, index] at put
    simp only [projections, remaining, index] at put
    exact put
  next le =>
    have before := Nat.mul_le_mul_right m (show j+1 ≤ i.val+1 by omega)
    rw [Nat.succ_mul] at before
    intro a
    refine (fr _ ?_).trans (old j hj a)
    rw [stageWrites, Finset.mem_union, mem_stageLocal, mem_rg]
    omega

#print axioms reassemble

end CVPRelease.GramRAM
