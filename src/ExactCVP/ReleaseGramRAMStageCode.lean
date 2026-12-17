import ExactCVP.ReleaseGramRAMBatch

/-!
# One complete GramCore step and the outer loop

The residual table starts at p and the read-only table at q. Both have
an extra target column. Register 216 is the number of basis columns left.
At index i this is also the number of updates after the pivot, including
the target. Register 215 holds the new denominator throughout the batch.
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
open GramCore (Table step)

open RSA.Machine.Primitives

def advanceOps : Ops :=
  [.add ⟨212, by decide⟩ ⟨212, by decide⟩ ⟨210, by decide⟩,
   .add ⟨213, by decide⟩ ⟨211, by decide⟩ ⟨210, by decide⟩]

def finishOps : Ops :=
  [.const ⟨25, by decide⟩ 1,
   .add ⟨211, by decide⟩ ⟨211, by decide⟩ ⟨210, by decide⟩,
   .mul ⟨214, by decide⟩ ⟨215, by decide⟩ ⟨25, by decide⟩,
   .sub ⟨216, by decide⟩ ⟨216, by decide⟩ ⟨25, by decide⟩]

def stageText : Text :=
  .seq diagonalText (.seq (block advanceOps) (.seq batchText (block finishOps)))

def gramText : Text := .whilePos ⟨216, by decide⟩ stageText
def stageProgram := code stageText
def gramProgram := code gramText

theorem stage_size : (lowered stageText).size = 67 := rfl
theorem gram_size : (lowered gramText).size = 72 := rfl
theorem gram_clean : coinFree (lowered gramText) = true := rfl

def stageTicks (m left : ℕ) := diagonalTicks m + (2 + (batchTicks m left + 4))

theorem stage_rate (m left : ℕ) :
    stageTicks m left = left*(23*m+17)+10*m+21 := by
  rw [stageTicks, (batch_rate m left).1, (tick_counts m).2.2.2.1]
  omega

def stageLocal : Finset ℕ := batchLocal ∪ {211,214,215,216}
def stageWrites (p m left : ℕ) := stageLocal ∪ rg p (left*m)
def gramWrites (p m n : ℕ) := stageWrites (p+m) m n

theorem mem_stageLocal {a : ℕ} :
    a ∈ stageLocal ↔ (20 ≤ a ∧ a < 28) ∨ (211 ≤ a ∧ a ≤ 216) ∨ a = 220 ∨ a = 256 := by
  simp only [stageLocal, Finset.mem_union, mem_batchLocal, Finset.mem_insert, Finset.mem_singleton]
  omega

theorem diagonal_sub : diagonalWrites ⊆ stageLocal := by
  intro a ha
  rw [diagonalWrites, Finset.mem_insert, mem_dotWrites] at ha
  rw [mem_stageLocal]
  omega

theorem batch_sub_stage (p m n : ℕ) : batchWrites p m n ⊆ stageWrites p m n :=
  Finset.union_subset_union Finset.subset_union_left (Finset.Subset.refl _)

variable {W : Window} {s u : Mem} {p q m n w k : ℕ} {A : Data m n} {t : Column m}
  {T : Table m n}

/-- Length of the suffix from just beyond the pivot through the target. -/
theorem cut_eq (i : Fin n) (m : ℕ) :
    (i.val+1)*m + (n-i.val)*m = (n+1)*m := by
  rw [← Nat.add_mul, show i.val+1+(n-i.val) = n+1 by omega]

theorem cut_sub (p m : ℕ) (i : Fin n) :
    rg (p+(i.val+1)*m) ((n-i.val)*m) ⊆ rg p ((n+1)*m) := by
  intro a ha
  have := cut_eq i m
  rw [mem_rg] at ha ⊢
  omega

theorem stage_sub_gram (p m : ℕ) (i : Fin n) :
    stageWrites (p+(i.val+1)*m) m (n-i.val) ⊆ gramWrites p m n := by
  apply Finset.union_subset_union (Finset.Subset.refl _)
  intro a ha
  have h := cut_eq i m
  rw [Nat.succ_mul, Nat.succ_mul] at h
  rw [mem_rg, Nat.succ_mul] at ha
  rw [mem_rg]
  omega

structure GramLayout (W : Window) (p q m n : ℕ) : Prop where
  pLow : 257 < p
  qLow : 257 < q
  pEnd : p+(n+1)*m ≤ W.hi
  qEnd : q+(n+1)*m ≤ W.hi
  count : n ≤ W.hi
  sep : Disjoint (rg q ((n+1)*m)) (rg p ((n+1)*m))

theorem GramLayout.room (h : GramLayout W p q m n) : 256 < W.hi := by
  have := h.pLow
  have := h.pEnd
  omega

theorem GramLayout.diagonal (h : GramLayout W p q m n) (i : Fin n) :
    DotLayout W (p+i.val*m) (q+i.val*m) m := by
  have := Edge.row_end i m
  have pe := h.pEnd
  have qe := h.qEnd
  rw [Nat.succ_mul] at pe qe
  exact ⟨h.pLow.trans_le (Nat.le_add_right ..), h.qLow.trans_le (Nat.le_add_right ..),
    by omega, by omega⟩

theorem GramLayout.batch (h : GramLayout W p q m n) (i : Fin n) :
    BatchLayout W (p+i.val*m) (q+(i.val+1)*m) (p+(i.val+1)*m) m (n-i.val) := by
  have := cut_eq i m
  have pe := h.pEnd
  have qe := h.qEnd
  refine ⟨(h.diagonal i).pLow, h.qLow.trans_le (Nat.le_add_right ..),
    h.pLow.trans_le (Nat.le_add_right ..), (h.diagonal i).pEnd, by omega, by omega,
    (Nat.sub_le ..).trans h.count, ?_, h.sep.mono (cut_sub q m i) (cut_sub p m i)⟩
  apply Finset.disjoint_left.mpr
  intro a ha hb
  rw [mem_rg] at ha hb
  rw [Nat.succ_mul] at hb
  omega

#print axioms gramProgram
#print axioms stageProgram
#print axioms GramLayout.batch

end CVPRelease.GramRAM
