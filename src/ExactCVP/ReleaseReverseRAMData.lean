import ExactCVP.ReleaseReverseRAMSave

/-! # Logical parameters and the four resident views of memory -/

namespace CVPRelease.ReverseRAM

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives
open CenterBits
open ScalarBounds (tapeBound ratBits)
open IntegerReverse (program before tapeBits)

open CVP.BinaryFiber CVPBase RationalChart

/-- These parameters describe the resident data. The fixed text takes
only the eight register values and the words specified by `Input`. -/
structure Request (d r D k len : ℕ) where
  A : Spec.Basis D (15*d+r)
  M : Maps (15*d) r
  J : ℕ
  hk : k ≤ 15*d+r
  t : Fin D → ℚ
  Q : ℚ
  y : Fin (15*d+r-k) → ℤ
  tape : Scalar.Tape len

abbrev Problem (d r D k w p : ℕ) := Request d r D k (tapeBits k w p)

variable {d r D k w p H Y left : ℕ} {a : Bases} {W : Window} {m u : Memory}
  {x : Problem d r D k w p}

namespace Problem

variable (x : Problem d r D k w p)

def matrix := levelMatrix x.A x.M x.J
def q := levelWidthSq x.A x.M x.J x.hk x.Q
def c := levelCenter x.A x.M x.J x.hk x.t x.y
def out := program w p x.q x.c x.tape
def answer := ChartBasis.concat (15*d+r) x.out x.y

/-- A row in physical order, computed with the exact rational chart
operations so the input encoding is executable on its own. -/
def rowWords (i : Fin k) :=
  let l := i.castLE x.hk
  let proj := fun v => Exact.div (Exact.dot (Exact.gs x.matrix l) v) (Exact.lengthSq x.matrix l)
  CenterRAM.rowWords (proj x.t) (laterRow l (fun j => proj (fun z => x.matrix z j)))

theorem row_eq (i : Fin k) :
    x.rowWords i = CenterRAM.rowWords (gsCoordinate x.matrix (i.castLE x.hk) x.t)
      (laterRow (i.castLE x.hk) (gsCoeff x.matrix (i.castLE x.hk))) := by
  simp only [rowWords, Exact.div_eq, Exact.dot_eq, Exact.gs_eq, Exact.lengthSq_eq]
  rfl

theorem row_length (i : Fin k) : (x.rowWords i).length = 2 + 2*(15*d+r) :=
  CenterRAM.rowWords_length ..

end Problem

/-- Numeric conditions on the supplied chart. In particular the center
and already computed integers have no separate size hypotheses. -/
structure Bounds (x : Problem d r D k w p) (H Y : ℕ) : Prop where
  fields : Fields x.matrix x.hk x.t x.q H
  suffixBits : ∀ j, (x.y j).natAbs.size ≤ Y
  precision : 1 ≤ p
  reservation : ∀ j, ratBits (x.q j) ≤ w

/-- Rows occupy consecutive records starting at the highest requested
index. Squared widths and chunks are in increasing index order. -/
structure Static (x : Problem d r D k w p) (a : Bases) (m : Memory) : Prop where
  rows : ∀ i : Fin k, WordsAt m (rowAt a.rows (15*d+r) k (i.val+1)) (x.rowWords i)
  pairs : ∀ i : Fin k, WordsAt m (a.qs+2*i.val) (qw (x.q i))
  suffix : WordsAt m (a.vec+k) (vw x.y)
  tags : Pilot.B.Tagged m a.src (List.ofFn x.tape)

/-- Entry condition. No word of the writable prefix is specified. -/
structure Input (x : Problem d r D k w p) (a : Bases) (m : Memory) : Prop
    extends Static x a m where
  regs : Registers a (15*d+r) a.rows k w p m

/-- At the guard `left` is the number of undrawn coordinates. -/
structure Invariant (x : Problem d r D k w p) (a : Bases) (left : ℕ) (m : Memory) : Prop
    extends Static x a m where
  regs : Registers a (15*d+r) (rowAt a.rows (15*d+r) k left) left w p m
  cells : ∀ j : Fin k, m (a.vec+j.val) = if left ≤ j.val then x.out j else 0

/-- This part of the frame also holds at every intermediate instruction. -/
theorem kept {vec j : ℕ} (fr : SameOutside (writes vec k) m u)
    (high : 256 < j) (sep : j ∉ rg vec k) : u j = m j := by
  apply fr
  rw [writes, Finset.mem_union]
  rintro (hit | hit)
  · have := bank_bound hit
    omega
  · contradiction

theorem Static.frame (h : Static x a m) (b : Separate a (15*d+r) k w p)
    (fr : SameOutside (writes a.vec k) m u) : Static x a u := by
  constructor
  · intro i j
    obtain ⟨lo, hi⟩ := row_range a.rows (15*d+r) i
    have hj := j.isLt.trans_eq (x.row_length i)
    have := b.rowsHigh
    refine (kept fr (by omega) ?_).trans (h.rows i j)
    exact fun hv => Finset.disjoint_left.mp b.rowsApart hv (mem_rg.mpr ⟨by omega, by omega⟩)
  · intro i j
    have hj : j.val < 2 := j.isLt
    have := b.qsHigh
    refine (kept fr (by omega) ?_).trans (h.pairs i j)
    exact fun hv => Finset.disjoint_left.mp b.qsApart hv (mem_rg.mpr ⟨by omega, by omega⟩)
  · intro j
    have := b.vecHigh
    exact (kept fr (by omega) (by rw [mem_rg]; omega)).trans (h.suffix j)
  · intro j
    have hj : j.val < tapeBits k w p := j.isLt.trans_eq List.length_ofFn
    have := b.srcHigh
    refine (kept fr (by omega) ?_).trans (h.tags j)
    exact fun hv => Finset.disjoint_left.mp b.tapeApart hv (mem_rg.mpr ⟨by omega, by omega⟩)

theorem Static.vector (h : Static x a m) {v : Fin k → ℤ}
    (prefixWords : ∀ j : Fin k, m (a.vec+j.val) = v j) :
    WordsAt m a.vec (vw (ChartBasis.concat (15*d+r) v x.y)) := by
  apply CenterRAM.coord_fields.mpr
  intro j
  rcases lt_or_ge j.val k with lt | le
  · rw [ChartBasis.concat_of_lt _ _ j lt]
    exact prefixWords ⟨j.val, lt⟩
  · rw [ChartBasis.concat_of_le _ _ j le]
    have hv := CenterRAM.coord_fields.mp h.suffix ⟨j.val-k, Nat.sub_lt_sub_right le j.isLt⟩
    rw [show a.vec+k+(⟨j.val-k, Nat.sub_lt_sub_right le j.isLt⟩ : Fin (15*d+r-k)).val =
      a.vec+j.val by dsimp; omega] at hv
    exact hv

theorem Invariant.history (i : Fin k) (h : Invariant x a (i.val+1) m) :
    WordsAt m a.vec (vw (ChartBasis.concat (15*d+r) (before i x.out) x.y)) := by
  apply h.toStatic.vector
  intro j
  rw [h.cells]
  rfl

theorem Invariant.vector (h : Invariant x a 0 m) : WordsAt m a.vec (vw x.answer) := by
  apply h.toStatic.vector
  intro j
  rw [h.cells, ite_eq_left (Nat.zero_le _)]

#print axioms Problem.rowWords
#print axioms Problem.answer
#print axioms Static.frame
#print axioms Invariant.history

end CVPRelease.ReverseRAM
