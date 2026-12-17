import ExactCVP.ReleaseFlagLayout
import ExactCVP.ReleaseCutGram
import ExactCVP.ReleaseGramRebase

/-!
# Projected query rows

The cut copies the input to the current allocation frontier. Its returned
pivot points to the first unfrozen column. Treating the remaining columns
as rows lets the rectangular transpose produce the query in row order.
-/

namespace CVPRelease.ProjectRows

open LinftySVP.Algorithm (Program)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives (coinFree)
open FlagLayout (Bases Layout)

/-- All register copies use the zero in the preserved header. -/
def cutOps : Ops :=
  [.add ⟨210, by decide⟩ ⟨241, by decide⟩ ⟨255, by decide⟩,
   .add ⟨211, by decide⟩ ⟨246, by decide⟩ ⟨255, by decide⟩,
   .add ⟨212, by decide⟩ ⟨244, by decide⟩ ⟨255, by decide⟩,
   .add ⟨216, by decide⟩ ⟨240, by decide⟩ ⟨255, by decide⟩,
   .add ⟨217, by decide⟩ ⟨247, by decide⟩ ⟨255, by decide⟩]

/-- Consume the Gram denominator before the transpose repurposes 214. -/
def suffixOps : Ops :=
  [.mul ⟨235, by decide⟩ ⟨214, by decide⟩ ⟨243, by decide⟩,
   .add ⟨200, by decide⟩ ⟨210, by decide⟩ ⟨255, by decide⟩,
   .add ⟨204, by decide⟩ ⟨216, by decide⟩ ⟨255, by decide⟩,
   .add ⟨206, by decide⟩ ⟨211, by decide⟩ ⟨255, by decide⟩]

/-- Export the shape and both addresses computed by the transpose. -/
def exportOps : Ops :=
  [.add ⟨230, by decide⟩ ⟨200, by decide⟩ ⟨255, by decide⟩,
   .add ⟨231, by decide⟩ ⟨204, by decide⟩ ⟨255, by decide⟩,
   .add ⟨232, by decide⟩ ⟨215, by decide⟩ ⟨255, by decide⟩,
   .add ⟨239, by decide⟩ ⟨217, by decide⟩ ⟨255, by decide⟩]

def projectText : Text :=
  .seq (block cutOps) (.seq CutGram.cutText (.seq (block suffixOps)
    (.seq ColumnRAM.transposeText (block exportOps))))

def program := GramRAM.code projectText

theorem size : (lowered projectText).size = 132 := rfl
theorem length (pc : ℕ) : (program pc).length = 132 := GramRAM.code_length ..
theorem clean : coinFree (lowered projectText) = true := rfl

/-- Both library programs occur at their actual relocated PCs. -/
theorem placement {P : Program} {pc : ℕ} (here : At P pc (program pc)) :
    At P (pc+5) (CutGram.cutProgram (pc+5)) ∧
    At P (pc+95) (ColumnRAM.transposeCode (pc+95)) := by
  change At P pc (fragment ctl (lowered (.seq (block cutOps)
    (.seq CutGram.cutText (.seq (block suffixOps)
      (.seq ColumnRAM.transposeText (block exportOps)))))) pc) at here
  exact ⟨here.second.first, here.second.second.second.first⟩

def ticks (m n k : ℕ) :=
  5 + (CutGram.ticks m n k + (4 + (ColumnRAM.transposeTicks (n-k) m + 4)))

theorem ticks_eq (m n k : ℕ) :
    ticks m n k = CutGram.ticks m n k + 12*((n-k)*m) + 8*(n-k) + 28 := by
  rw [ticks, ColumnRAM.transpose_ticks]
  omega

def source (a : Bases) (m k : ℕ) := a.free + k*m

/-- Each of the two transpose buffers includes a trailing vector of r words. -/
def words (m r : ℕ) := r*m+r

def q (a : Bases) (m n k : ℕ) := source a m k + words m (n-k)

def frontier (a : Bases) (m n k : ℕ) := q a m n k + words m (n-k)

def window (a : Bases) (m n k w : ℕ) : Window :=
  ⟨258, frontier a m n k, 3 * GramActual.field m n w, by decide⟩

variable {a : Bases} {L m n k w i : ℕ}

theorem source_end (a : Bases) (m : ℕ) (hk : k ≤ n) :
    source a m k + (n-k)*m = a.free + n*m := by
  rw [source, Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le hk]

theorem q_eq (a : Bases) (m : ℕ) (hk : k ≤ n) :
    q a m n k = a.free + n*m + (n-k) := by
  rw [q, words, ← Nat.add_assoc, source_end a m hk]

/-- Even for a one-column suffix the transpose extends past the last
word written by the cut. The two calls may overlap on dead target words. -/
theorem cut_end (a : Bases) (m : ℕ) (hk : k < n) :
    a.free + (n+1)*m ≤ frontier a m n k := by
  have h : m ≤ (n-k)*m := Nat.le_mul_of_pos_left _ (by omega)
  rw [frontier, q_eq a m hk.le, words, Nat.succ_mul]
  omega

theorem original_end (lay : Layout L m n a) : a.cols + (n+1)*m ≤ a.free := by
  have := lay.matrix
  have := lay.transformation
  rw [Nat.succ_mul]
  omega

theorem free_high (lay : Layout L m n a) : 257 < a.free := by
  have := lay.changeHigh
  have := lay.transformation
  omega

theorem gram_layout (lay : Layout L m n a) (hk : k < n) (hn : n ≤ m) (w : ℕ) :
    GramRAM.GramLayout (window a m n k w) a.free a.cols m n := by
  have hp := free_high lay
  have hq := lay.colsHigh
  have old := original_end lay
  have bound := cut_end a m hk
  have dim : m ≤ (n+1)*m := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨hp, hq, bound, ?_, ?_, ?_⟩
  · change _ ≤ frontier a m n k
    omega
  · change _ ≤ frontier a m n k
    omega
  · apply Finset.disjoint_left.mpr
    intro i hi hj
    rw [mem_rg] at hi hj
    omega

theorem transpose_layout (lay : Layout L m n a) (k w : ℕ) :
    ColumnRAM.Layout (window a m n k w) (source a m k) (n-k) m := by
  refine ⟨(free_high lay).trans_le (Nat.le_add_right ..), le_rfl, ?_⟩
  have h : m ≤ (n+1)*(m+2*w) :=
    (Nat.le_add_right ..).trans (Nat.le_mul_of_pos_left _ (by omega))
  have : m.size ≤ m := Nat.size_le.mpr Nat.lt_two_pow_self
  change m.size ≤ 3 * GramActual.field m n w
  unfold GramActual.field
  omega

def cutRegs : Finset ℕ := {210,211,212,216,217}
def suffixRegs : Finset ℕ := {200,204,206,235}
def exportRegs : Finset ℕ := {230,231,232,239}

def writes (a : Bases) (m n k : ℕ) : Finset ℕ :=
  cutRegs ∪ (CutGram.writes a.free m n ∪ (suffixRegs ∪
    (ColumnRAM.transposeWrites (q a m n k) (words m (n-k)) ∪ exportRegs)))

theorem mem_writes :
    i ∈ writes a m n k ↔
      (20 ≤ i ∧ i < 28) ∨ i = 200 ∨ i = 204 ∨ i = 206 ∨ (210 ≤ i ∧ i ≤ 217) ∨
      i = 220 ∨ (230 ≤ i ∧ i ≤ 232) ∨ i = 235 ∨ i = 239 ∨ i = 256 ∨
      (a.free ≤ i ∧ i < a.free + (n+1)*m) ∨ (q a m n k ≤ i ∧ i < frontier a m n k) := by
  simp only [writes, Finset.mem_union, cutRegs, suffixRegs, exportRegs, Finset.mem_insert,
    Finset.mem_singleton, CutGram.mem_writes, ColumnRAM.mem_transpose, frontier]
  omega

#print axioms cutOps
#print axioms suffixOps
#print axioms exportOps
#print axioms projectText
#print axioms program
#print axioms placement
#print axioms ticks
#print axioms window
#print axioms writes
#print axioms gram_layout
#print axioms transpose_layout

end CVPRelease.ProjectRows
