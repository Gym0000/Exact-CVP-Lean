import ExactCVP.ReleaseBackRAMCost

/-! # Two calling conventions for the same text -/

namespace CVPRelease.BackRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Backsolve (Table Vec Small)
open Edge (TableAt RowAt)
open LinftySVP.Algorithm renaming Memory → Mem, bits → wordBits

variable {W : Window} {s : Mem} {m q out off n k w : ℕ} {A : Table n} {b o : Vec n}

/-- Common layout for the square matrix and the vector written by the loop. -/
structure Buffers (W : Window) (m out n : ℕ) : Prop where
  outHigh : 256 < out
  outEnd : out+n ≤ W.hi
  matrixHigh : 256 < m
  matrixEnd : m+n*n ≤ W.hi
  free : Disjoint (rg m (n*n)) (rg out n)

/-- Column c of the matrix supplies the right hand side, with no offsets.
The value in header 216 is immaterial. -/
def columnPorts (m out : ℕ) (c : Fin n) : Ports := ⟨m, m+c.val, out, n, 0, false⟩

def column (A : Table n) (c : Fin n) : Vec n := fun i => A i c

theorem Buffers.columnLayout (l : Buffers W m out n) (c : Fin n) :
    Layout W (columnPorts m out c) n := by
  refine ⟨l.outHigh, l.outEnd, l.matrixHigh, l.matrixEnd, l.free, fun h => h, ?_,
    by simp [columnPorts]⟩
  intro i
  dsimp only [columnPorts]
  rw [Nat.add_right_comm]
  have mem := Edge.row_mem m i c
  have := mem_rg.mp mem
  have := l.matrixHigh
  have := l.matrixEnd
  exact ⟨by omega, by omega, Finset.disjoint_left.mp l.free mem⟩

theorem column_input {c : Fin n} (args : Args (columnPorts m out c) n k s)
    (matrix : TableAt s m A) :
    Input (columnPorts m out c) k A (column A c) (fun _ => 0) s := by
  refine ⟨args, matrix, ?_, fun _ => rfl⟩
  intro i
  dsimp only [columnPorts, column]
  rw [Nat.add_right_comm]
  exact matrix i c

theorem column_small (c : Fin n) (fit : Edge.FitsTable w A) :
    Small w A (column A c) (fun _ => 0) :=
  ⟨fit, fun i => fit i c, fun _ => Nat.zero_le _⟩

/-- One size-reduction call. The target is already a column of the cache.
Only indices strictly below c are solved. -/
theorem column_run (c : Fin n) (l : Buffers W m out n)
    (args : Args (columnPorts m out c) n c.val s) (matrix : TableAt s m A)
    (fit : Edge.FitsTable w A) (wide : width n w n ≤ (W.env 0).width) :
    Runs W backText s (backTicks n c.val) (writes (columnPorts m out c).out n)
      (Solved (columnPorts m out c) c.val w A (column A c) (fun _ => 0)) :=
  back_run (p := columnPorts m out c) (w := w) (l.columnLayout c) c.isLt.le
    (column_input args matrix) (column_small c fit) wide

/-- Contiguous target and displacement arrays. -/
def vectorPorts (m q out off : ℕ) : Ports := ⟨m, q, out, 1, off, true⟩

theorem Buffers.vectorLayout (l : Buffers W m out n)
    (qHigh : 256 < q) (qEnd : q+n ≤ W.hi) (qFree : Disjoint (rg q n) (rg out n))
    (offHigh : 256 < off) (offEnd : off+n ≤ W.hi) (offFree : Disjoint (rg off n) (rg out n)) :
    Layout W (vectorPorts m q out off) n := by
  refine ⟨l.outHigh, l.outEnd, l.matrixHigh, l.matrixEnd, l.free, fun _ => Nat.one_pos, ?_,
    fun _ => ⟨offHigh, offEnd, offFree⟩⟩
  intro i
  simp only [vectorPorts, Nat.mul_one]
  exact ⟨by omega, by omega, Finset.disjoint_left.mp qFree (mem_rg.mpr (by omega))⟩

theorem vector_input (args : Args (vectorPorts m q out off) n k s)
    (matrix : TableAt s m A) (target : RowAt s q b) (shift : RowAt s off o) :
    Input (vectorPorts m q out off) k A b o s := by
  refine ⟨args, matrix, ?_, shift⟩
  intro i
  simpa only [vectorPorts, Nat.mul_one] using target i

/-- Full-rank call for one supplied enumeration displacement. -/
theorem vector_run (l : Layout W (vectorPorts m q out off) n)
    (args : Args (vectorPorts m q out off) n n s)
    (matrix : TableAt s m A) (target : RowAt s q b) (shift : RowAt s off o)
    (small : Small w A b o) (wide : width n w 1 ≤ (W.env 0).width) :
    Runs W backText s (backTicks n n) (writes (vectorPorts m q out off).out n)
      (Solved (vectorPorts m q out off) n w A b o) :=
  back_run (p := vectorPorts m q out off) (w := w) l le_rfl
    (vector_input args matrix target shift) small wide

#print axioms column_run
#print axioms vector_run

end CVPRelease.BackRAM
