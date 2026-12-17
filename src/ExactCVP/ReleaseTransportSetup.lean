import ExactCVP.ReleaseTransportCode

/-!
# Charged installation of the signed matrix image arguments

The setup copies register 202 before the matrix kernel reuses it as a
counter. The three persistent descriptors and the two signed source arrays
survive even when the latter alias each other.
-/

namespace CVPRelease.Transport

open LinftySVP.Algorithm (Memory addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op renaming instruction → instrOf, eval → evalOp,
  writeAddress → writtenAt
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun)
open Spec (Coeff)

variable {n L w base src dst : ℕ} {U : Tiny.Change n} {z : Coeff n} {m u : Memory}

/-- This frame applies at any prefix, including the middle of either loop. -/
theorem Entry.preserved (h : Entry L w base src dst U z m)
    (fr : SameOutside (writes dst n) m u) :
    u 240 = (n : ℤ) ∧ u 242 = (L : ℤ) ∧ u 245 = (base : ℤ) ∧
      MatVec.Inputs base src w U z u := by
  have hd := h.high
  have permanent (j : ℕ) (lo : 240 ≤ j) (hi : j ≤ 245) : u j = m j :=
    fr j (by rw [mem_writes]; omega)
  have source (j : ℕ) (lo : 258 ≤ j) (hi : j < dst) : u j = m j :=
    fr j (by rw [mem_writes]; omega)
  refine ⟨(permanent 240 le_rfl (by decide)).trans h.rank,
    (permanent 242 (by decide) (by decide)).trans h.wire,
    (permanent 245 (by decide) le_rfl).trans h.matrix,
    ?_, ?_, h.payload.matrixBits, h.payload.vectorBits⟩
  · intro i j
    have a := h.matrixHigh
    have b := h.matrixEnd
    have idx := Edge.row_mem base i j
    rw [mem_rg] at idx
    exact (source _ (by omega) (by omega)).trans (h.payload.data i j)
  · intro i
    have a := h.vectorHigh
    have b := h.vectorEnd
    exact (source _ (by omega) (by omega)).trans (h.payload.vec i)

/-- Six real instructions. The unused multiplier slot can contain any integer. -/
theorem setup_exact (h : Entry L w base src dst U z m) :
    ∃ u, ExactRun (window L w dst n) (block setupOps) m u 6 setupWrites ∧
      MatVec.Args base src dst n n (u 215) true u ∧ MatVec.Inputs base src w U z u := by
  let W := window L w dst n
  have lay := h.layout
  have room : 256 < W.hi := lay.room
  have rank : addressBits n ≤ (W.env 0).width := address_word lay.rows
  have mat : addressBits base ≤ (W.env 0).width :=
    address_word ((Nat.le_add_right ..).trans lay.matrixEnd)
  have vec : addressBits src ≤ (W.env 0).width :=
    address_word ((Nat.le_add_right ..).trans lay.vectorEnd)
  have out : addressBits dst ≤ (W.env 0).width :=
    address_word ((Nat.le_add_right ..).trans lay.outputEnd)
  have one : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W setupOps m := by
    simp [setupOps, safeBlock, safeOp, Named.Op.lower, instrOf, evalOp, operands,
      memoryAddresses, Finsupp.update_apply, h.rank, h.matrix, h.vector, h.dest,
      rank, mat, vec, out]
    omega
  have wr : writesIn setupWrites setupOps m := by
    simp [setupOps, setupWrites, writesIn, Named.Op.lower, writtenAt]
  have path := ExactRun.ofBlock setupOps safe wr
  have keep := h.preserved (path.frame.mono Finset.subset_union_left)
  refine ⟨_, path, ?_, keep.2.2.2⟩
  constructor <;> simp [setupOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply,
    h.rank, h.matrix, h.vector, h.dest]

/-- All premises needed by the straight-line return code. -/
structure Copied (L dst : ℕ) (y : Coeff n) (m : Memory) : Prop where
  rank : m 240 = (n : ℤ)
  wire : m 242 = (L : ℤ)
  dest : m 204 = (dst : ℤ)
  image : Edge.RowAt m dst y

/-- Invoke the actual unscaled product. In particular, for rank zero the
kernel still executes its prologue and final failed test. -/
theorem image_exact (h : Entry L w base src dst U z m)
    (setup : ExactRun (window L w dst n) (block setupOps) m u 6 setupWrites)
    (args : MatVec.Args base src dst n n (u 215) true u)
    (input : MatVec.Inputs base src w U z u) :
    ∃ v, ExactRun (window L w dst n) MatVec.imageText u v (MatVec.ticks n n)
      (MatVec.writes dst n) ∧ Copied L dst (Tiny.push U z) v ∧
      Edge.Observed MatVec.imageText u (MatVec.schedule base src dst 1 U z) := by
  obtain ⟨v, path, out, log⟩ := MatVec.image_exact h.layout args input (Nat.le_add_right ..)
  have fr : SameOutside (writes dst n) m v :=
    (setup.frame.mono Finset.subset_union_left).trans
      (path.frame.mono (Finset.subset_union_left.trans Finset.subset_union_right))
  obtain ⟨rank, wire, _⟩ := h.preserved fr
  have high := h.high
  have dest : v 204 = (dst : ℤ) :=
    (path.frame 204 (by rw [MatVec.mem_writes]; omega)).trans
      ((setup.frame 204 (by decide)).trans h.dest)
  rw [Tiny.push_eq]
  exact ⟨v, path, ⟨rank, wire, dest, out⟩, log⟩

#print axioms Entry.preserved
#print axioms setup_exact
#print axioms image_exact

end CVPRelease.Transport
