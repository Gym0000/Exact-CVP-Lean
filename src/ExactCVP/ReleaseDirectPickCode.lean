import ExactCVP.ReleaseSparsePairs
import ExactCVP.ReleaseListFuel
import ExactCVP.ReleaseFlagStage
import ExactCVP.ReleaseTransfers

/-! # Direct choice from a resident list

The only high addresses read before being written are the caller's three
inputs and the shared zero row. Neither the input list nor the cleared
instance needs to be moved. The layouts also cover the older 258-based
list interface, with 257 kept out of the entire window.
-/

namespace CVPRelease.DirectPick

open LinftySVP.Algorithm (Memory Program State bits addressBits run)
open LinftySVP.Algorithm.Structured (SameOutside At fragment fragment_length fragment_seq)
open RSA.Machine.Primitives (coinFree)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Edge (Fits TableAt RowAt ExactRun)
open ScoreRAM (clearedX clearedV)

open scoped RSA.Machine.Primitives

structure Site where
  rows : ℕ
  matrix : ℕ
  target : ℕ
  free : ℕ

def bases (d : Site) (u n : ℕ) : SparsePairs.Bases :=
  let sums := d.free + n
  let scores := sums + u*n
  ⟨d.rows,d.free,d.free,d.matrix,d.target,sums,scores,scores+u⟩

def finish (d : Site) (u n : ℕ) := d.free+n+u*n+u+n

structure Bounds (d : Site) (m n u : ℕ) : Prop where
  rows : 258 ≤ d.rows
  matrix : 258 ≤ d.matrix
  target : 258 ≤ d.target
  rowsEnd : d.rows + u*n ≤ d.free
  matrixEnd : d.matrix + m*n ≤ d.free
  targetEnd : d.target + m ≤ d.free

structure Instance (d : Site) (m n : ℕ) (s : Memory) : Prop where
  dim : s 165 = (m : ℤ)
  stride : s 166 = (n : ℤ)
  matrix : s 167 = (d.matrix : ℤ)
  target : s 168 = (d.target : ℤ)

structure Args (d : Site) (m n u : ℕ) (s : Memory) : Prop extends Instance d m n s where
  count : s 41 = (u : ℤ)
  source : s 218 = (d.rows : ℤ)
  free : s 248 = (d.free : ℤ)

structure Input {m n : ℕ} (d : Site) (A : Basis m n) (t : Fin m → ℚ)
    (xs : List (Coeff n)) (s : Memory) : Prop where
  bounds : Bounds d m n xs.length
  args : Args d m n xs.length s
  rows : TableAt s d.rows xs.get
  matrix : TableAt s d.matrix (clearedX A t)
  target : RowAt s d.target (clearedV A t)
  tail : Guest.Clean d.free s

/-- Both 204 and 205 receive register 248, before any high writes. -/
def loadOps : Ops :=
  [.const r[20] 0, .add r[200] r[41] r[20], .const r[201] 1,
   .add r[203] r[218] r[20], .add r[204] r[248] r[20], .add r[205] r[248] r[20],
   .add r[210] r[165] r[20], .add r[211] r[166] r[20],
   .add r[212] r[167] r[20], .add r[213] r[168] r[20]]

/-- The answer buffer follows exactly u scores. Keep its base in 217 and
the new exclusive end in 225 throughout the scan. -/
def allocOps : Ops :=
  [.add r[214] r[204] r[211], .mul r[216] r[200] r[211],
   .add r[216] r[214] r[216], .add r[206] r[216] r[200],
   .add r[217] r[206] r[20], .add r[225] r[206] r[211]]

def setup : Text := .seq (block loadOps) (block allocOps)
def text : Text := .seq setup SparsePairs.searchText
def program (pc : ℕ) : Program := fragment ctl (lowered text) pc

theorem clean : coinFree (lowered text) = true := rfl
theorem setup_size : (lowered setup).size = 16 := rfl
theorem size : (lowered text).size = 145 := rfl
theorem length (pc : ℕ) : (program pc).length = 145 := by
  rw [program,fragment_length,size]

theorem split (pc : ℕ) :
    program pc = fragment ctl (lowered setup) pc ++ SparsePairs.searchProgram (pc+16) := by
  change fragment ctl (.seq (lowered setup) (lowered SparsePairs.searchText)) pc = _
  rw [fragment_seq,setup_size]
  rfl

def regs : Finset ℕ := {20,200,201,203,204,205,206,210,211,212,213,214,216,217,225}
def writes (d : Site) (u n : ℕ) :=
  regs ∪ SparsePairs.searchWrites (bases d u n) u n
def ticks (u m n : ℕ) := 16 + SparsePairs.searchTicks u m n
def arena (d : Site) (A : Basis m n) (t : Fin m → ℚ) (w u : ℕ) :=
  SparsePairs.window (finish d u n) A t w u 1

variable {m n u w : ℕ} {d : Site} {W : Window} {s v z : Memory}
  {A : Basis m n} {t : Fin m → ℚ} {xs : List (Coeff n)}

theorem Bounds.high (b : Bounds d m n u) : 258 ≤ d.free :=
  b.rows.trans ((Nat.le_add_right ..).trans b.rowsEnd)

theorem Bounds.layout (b : Bounds d m n u) (room : finish d u n ≤ W.hi) :
    SparsePairs.Layout W (bases d u n) m n u 1 := by
  unfold finish at room
  have high := b.high
  have read (a k : ℕ) (lo : 258 ≤ a) (hi : a+k ≤ d.free+n) :
      SparsePairs.Readable W (bases d u n) (u*1) n a k := by
    refine ⟨⟨lo,by omega⟩,Finset.disjoint_left.mpr ?_⟩
    intro i x y
    simp only [bases,SparsePairs.outputs,Finset.mem_union,mem_rg,Nat.mul_one] at x y
    omega
  obtain ⟨l,x,y,le,xe,ye⟩ := b
  refine ⟨read _ _ l ?_,read _ _ high ?_,read _ _ high ?_,read _ _ x ?_,read _ _ y ?_,
    ⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,apart_disjoint (.inl ?_),apart_disjoint (.inl ?_),
    apart_disjoint (.inl ?_)⟩ <;> simp only [bases,Nat.one_mul,Nat.mul_one] <;> omega

theorem zero_product (xs : List (Coeff n)) :
    Orient.pairSums 0 xs [0] = xs := by
  unfold Orient.pairSums List.product
  induction xs with
  | nil => rfl
  | cons x xs ih => simp at ih ⊢; exact ih

theorem regs_range {i : ℕ} (h : i ∈ regs) : i = 20 ∨ 200 ≤ i ∧ i ≤ 225 := by
  simp only [regs,Finset.mem_insert,Finset.mem_singleton] at h
  omega

theorem mem_output {i : ℕ} :
    i ∈ SparsePairs.outputs (bases d u n) u n ↔ d.free+n ≤ i ∧ i < finish d u n := by
  simp only [SparsePairs.outputs,bases,finish,Finset.mem_union,mem_rg]
  omega

theorem mem_writes {i : ℕ} :
    i ∈ writes d u n ↔ i ∈ regs ∪ SparsePairs.low ∨ d.free+n ≤ i ∧ i < finish d u n := by
  rw [writes,Finset.mem_union,SparsePairs.mem_searchWrites,mem_output,Finset.mem_union,
    SparsePairs.mem_low,← or_assoc]

theorem low_range {i : ℕ} (h : i ∈ regs ∪ SparsePairs.low) :
    i < 140 ∨ 200 ≤ i ∧ i ≤ 256 := by
  rw [Finset.mem_union,SparsePairs.mem_low] at h
  rcases h with h | h
  · have := regs_range h
    omega
  · omega

theorem space (b : Bounds d m n u) :
    (writes d u n).card = 49 + (u*n+u+n) := by
  have eq : writes d u n = (regs ∪ SparsePairs.low) ∪ rg (d.free+n) (u*n+u+n) := by
    ext i
    simp only [mem_writes,Finset.mem_union,mem_rg,finish,Nat.add_assoc]
  have dis : Disjoint (regs ∪ SparsePairs.low) (rg (d.free+n) (u*n+u+n)) := by
    refine Finset.disjoint_left.mpr fun i hi hj => ?_
    have := low_range hi
    have := b.high
    rw [mem_rg] at hj
    omega
  have overlap : regs ∩ SparsePairs.low = {20} := by
    ext i
    simp only [Finset.mem_inter,regs,Finset.mem_insert,Finset.mem_singleton,SparsePairs.mem_low]
    omega
  have low := Finset.card_union_add_card_inter regs SparsePairs.low
  rw [overlap,Finset.card_singleton,SparsePairs.low_space,show regs.card = 15 by decide] at low
  rw [eq,Finset.card_union_of_disjoint dis,
    show (regs ∪ SparsePairs.low).card = 49 by omega]
  simp [rg]

#print axioms loadOps
#print axioms allocOps
#print axioms setup
#print axioms text
#print axioms program
#print axioms clean
#print axioms Bounds.layout
#print axioms zero_product
#print axioms space

end CVPRelease.DirectPick
