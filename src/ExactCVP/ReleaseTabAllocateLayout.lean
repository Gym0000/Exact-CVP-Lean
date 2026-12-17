import ExactCVP.ReleaseTabSelect
import ExactCVP.ReleaseAppendRoots
import ExactCVP.ReleaseFlagStage

/-!
# Allocating a selector after an auxiliary forest

Only the three input intervals are constrained. Their order, any gaps, and
every initial word at or above the free pointer are immaterial.
-/

namespace CVPRelease.TabAllocate

open LinftySVP.Algorithm (Memory Program State run addressBits bits)
open LinftySVP.Algorithm.Structured (SameOutside At fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Split (IntTable)
open Edge (TableAt RowAt ExactRun)
open TableRows (distinct select score margin)
open TabSelect (Scalars Buffers Represents answer dataWidth digits)

/-- Independent addresses as supplied by the outer controller. -/
structure Bases where
  raw : ℕ
  matrix : ℕ
  target : ℕ
  free : ℕ

/-- The end inequalities are non-strict, even for zero-length arrays. -/
structure Below (D : Bases) (m l u : ℕ) : Prop where
  rawHigh : 265 ≤ D.raw
  matrixHigh : 265 ≤ D.matrix
  targetHigh : 265 ≤ D.target
  rawEnd : D.raw + u*l ≤ D.free
  matrixEnd : D.matrix + m*l ≤ D.free
  targetEnd : D.target + m ≤ D.free

/-- Words retained by the surrounding computation. -/
structure Durable (D : Bases) (c : Scalars) (m l : ℕ) (s : Memory) : Prop where
  ambient : s 140 = (m : ℤ)
  stride : s 141 = (l : ℤ)
  matrix : s 142 = (D.matrix : ℤ)
  target : s 143 = (D.target : ℤ)
  rank : s 144 = (c.n₀ : ℤ)
  scale : s 145 = c.e
  numerator : s 146 = c.b
  denominator : s 147 = c.q

/-- There is no pending-tree, quota, width or scratch argument. -/
structure Ports (D : Bases) (c : Scalars) (m l u : ℕ) (s : Memory) : Prop where
  durable : Durable D c m l s
  free : s 113 = (D.free : ℤ)
  count : s 117 = (u : ℤ)
  raw : s 118 = (D.raw : ℤ)

variable {m l u : ℕ}

structure Input (D : Bases) (c : Scalars) (X : IntTable m l) (y : Fin m → ℤ)
    (xs : List (Coeff l)) (s : Memory) : Prop where
  ports : Ports D c m l xs.length s
  matrix : TableAt s D.matrix X
  target : RowAt s D.target y
  rows : TableAt s D.raw xs.get

/-- Address of the distinct coefficient table after keys, marks and occurrence IDs. -/
def dense (F u : ℕ) := F + u + u + u

/-- Reserve space for all original rows, even if many are duplicates. -/
def output (F u l : ℕ) := dense F u + u*l

def top (F u l : ℕ) := output F u l + u*l

def capacity (u l : ℕ) := u * (2*l+3)

theorem top_eq (F u l : ℕ) : top F u l = F + capacity u l := by
  unfold top output dense capacity
  ring

/-- Scores reuse packed keys. Survivor IDs reuse marks. The third array
retains the last chronological occurrence of each distinct row. -/
def buffers (D : Bases) (u l : ℕ) : Buffers :=
  ⟨⟨D.raw, D.free, D.free+u, D.free+u+u, dense D.free u⟩,
    D.matrix, D.target, D.free, D.free+u, output D.free u l⟩

def window (F m l u w : ℕ) := TabSelect.window (top F u l) m l u w

variable {D : Bases} {W : Window}

theorem Below.high (h : Below D m l u) : 265 ≤ D.free :=
  h.rawHigh.trans ((Nat.le_add_right ..).trans h.rawEnd)

/-- Separation is obtained from the incoming frontier alone. In particular
there is no requirement that the last live coefficient end at the frontier. -/
theorem Below.allocation (h : Below D m l u) (hi : top D.free u l ≤ W.hi) :
    TabSelect.Allocation W (buffers D u l) m l u := by
  have hf := h.high
  obtain ⟨_, _, _, _, _, _⟩ := h
  unfold top output dense at hi
  have lay : DistinctRows.Layout W (buffers D u l).rows u l l := by
    refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, Or.inl ?_, ⟨?_, ?_, Or.inl ?_, Or.inl ?_⟩⟩,
      ?_, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
      simp only [buffers, dense, Finset.disjoint_left, DistinctRows.mem_workspace,
        Finset.mem_union, mem_rg] <;> intros <;> omega
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, lay, ?_, ?_⟩ <;>
    simp only [buffers, output, dense, Finset.disjoint_left, TabSelect.scratch,
      Finset.mem_union, DistinctRows.mem_workspace, mem_rg] <;> intros <;> omega

theorem Below.layout (h : Below D m l u) (w : ℕ) :
    TabSelect.Allocation (window D.free m l u w) (buffers D u l) m l u :=
  h.allocation le_rfl

#print axioms buffers
#print axioms top
#print axioms capacity
#print axioms window
#print axioms top_eq
#print axioms Below.layout

end CVPRelease.TabAllocate
