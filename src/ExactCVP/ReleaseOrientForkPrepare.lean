import ExactCVP.ReleaseOrientForkFront

/-! # Paid construction of both sets of pointers from the original words -/

namespace CVPRelease.OrientFork

open LinftySVP.Algorithm (Memory Program State run bits addressBits)
open LinftySVP.Algorithm.Structured (At fragment SameOutside Op testState testState_pc transfer
  transfer_pc transfer_mem)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix writeTarget)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Parameters (Schedule hot)
open Spec (Basis Coeff)
open Edge (Fits RowAt TableAt ExactRun rowView)

variable {m n : ℕ}

open LinftySVP.Algorithm.Structured.Named.Op (lower)
variable {r : Request m n} {s y : Memory} {W : Window} {k : ℕ}

structure ScoreArgs (r : Request m n) (s : Memory) : Prop where
  zero : s 209 = 0
  rows : s 210 = (m : ℤ)
  cols : s 211 = (n : ℤ)
  matrix : s 212 = (r.matrix : ℤ)
  target : s 213 = (r.target : ℤ)

theorem score_exact (a : Raw r s) (space : r.F ≤ W.hi) :
    ∃ y, ExactRun W (block scoreOps) s y 5 low ∧ ScoreArgs r y ∧
      y 222 = s 222 ∧ y 225 = s 225 := by
  have hi := a.layout.high
  have la := a.layout.matrix.last
  have lt := a.layout.target.last
  have lh := a.layout.shift.last
  have wm : bits (s 120) ≤ (W.env 0).width := by
    rw [a.regs.rows]; exact address_word (by omega)
  have wn : bits (s 121) ≤ (W.env 0).width := by
    rw [a.regs.cols]; exact address_word (by omega)
  have wp : bits (s 130) ≤ (W.env 0).width := by
    rw [a.regs.matrix]; exact address_word (by omega)
  have wq : bits (s 131) ≤ (W.env 0).width := by
    rw [a.regs.target]; exact address_word (by omega)
  have safe : safeBlock W scoreOps s := by
    simp [scoreOps, safeBlock, safeOp, lower, Op.instruction, Op.eval, Finsupp.update_apply,
      memoryAddresses, operands, wm, wn, wp, wq]
    omega
  have written : writesIn low scoreOps s := by
    simp [scoreOps, writesIn, lower, Op.writeAddress, mem_low]
  refine ⟨_, ExactRun.ofBlock scoreOps safe written, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    simp [scoreOps, evalBlock, lower, Op.eval, Finsupp.update_apply, a.regs.rows,
      a.regs.cols, a.regs.matrix, a.regs.target]

structure Sources (r : Request m n) (s : Memory) : Prop extends ScoreArgs r s where
  u : s 200 = (r.u : ℤ)
  v : s 201 = (r.v : ℤ)
  x : s 203 = (r.x : ℤ)
  y : s 204 = (r.y : ℤ)
  shift : s 205 = (r.shift : ℤ)
  sums : s 214 = (r.F : ℤ)

theorem list_exact (a : Raw r s) (room : Room r W) (h : ScoreArgs r s) :
    ∃ y, ExactRun W (block listOps) s y 6 low ∧ Sources r y := by
  have hi := room.test.bank
  have space := room.base
  have lx := a.layout.left.last
  have ly := a.layout.right.last
  have lh := a.layout.shift.last
  have wu : bits (s 124) ≤ (W.env 0).width :=
    a.regs.u ▸ room.test.data (OrientTest.width_left ..)
  have wv : bits (s 125) ≤ (W.env 0).width :=
    a.regs.v ▸ room.test.data (OrientTest.width_right ..)
  have wx : bits (s 126) ≤ (W.env 0).width := by
    rw [a.regs.x]; exact address_word (by omega)
  have wy : bits (s 127) ≤ (W.env 0).width := by
    rw [a.regs.y]; exact address_word (by omega)
  have wh : bits (s 128) ≤ (W.env 0).width := by
    rw [a.regs.shift]; exact address_word (by omega)
  have wf : bits (s 129) ≤ (W.env 0).width := by
    rw [a.regs.free]; exact address_word space
  have safe : safeBlock W listOps s := by
    simp [listOps, safeBlock, safeOp, lower, Op.instruction, Op.eval, Finsupp.update_apply,
      memoryAddresses, operands, h.zero, wu, wv, wx, wy, wh, wf]
    omega
  have written : writesIn low listOps s := by
    simp [listOps, writesIn, lower, Op.writeAddress, mem_low]
  refine ⟨_, ExactRun.ofBlock listOps safe written, ⟨?_, ?_, ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [listOps, evalBlock, lower, Op.eval, Finsupp.update_apply, h.zero, h.rows, h.cols,
      h.matrix, h.target, a.regs.u, a.regs.v, a.regs.x, a.regs.y, a.regs.shift, a.regs.free]

/-- These two pointers are installed before the search. Neither is
borrowed by the actual search, even during its prefix. -/
structure Pointers (r : Request m n) (s : Memory) : Prop where
  answer : s 217 = (r.bases.answer : ℤ)
  tail : s 225 = (r.stop : ℤ)

theorem alloc_exact (a : Sources r s) (room : Room r W) (last : r.stop ≤ W.hi) :
    ∃ y, ExactRun W (block allocOps) s y 6 low ∧
      SparsePairs.Args r.bases m n r.u r.v y ∧ Pointers r y := by
  have hi := room.test.bank
  have wu : bits (s 200) ≤ (W.env 0).width :=
    a.u ▸ room.test.data (OrientTest.width_left ..)
  have wv : bits (s 201) ≤ (W.env 0).width :=
    a.v ▸ room.test.data (OrientTest.width_right ..)
  have wf : bits (s 214) ≤ (W.env 0).width := a.sums ▸ address_word room.base
  have wn : bits (s 211) ≤ (W.env 0).width := a.cols ▸ room.test.rank
  unfold Request.stop Request.count at last
  have prod : bits (s 200 * s 201) ≤ (W.env 0).width := by
    rw [a.u, a.v, ← Nat.cast_mul]
    exact address_word (by omega)
  have words : bits (s 200 * s 201 * s 211) ≤ (W.env 0).width := by
    rw [a.u, a.v, a.cols, ← Nat.cast_mul, ← Nat.cast_mul]
    exact address_word (by omega)
  have scores : bits (s 214 + s 200 * s 201 * s 211) ≤ (W.env 0).width := by
    rw [a.sums, a.u, a.v, a.cols, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_add]
    exact address_word (by omega)
  have ans : bits (s 214 + s 200 * s 201 * s 211 + s 200 * s 201) ≤ (W.env 0).width := by
    rw [a.sums, a.u, a.v, a.cols, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_add]
    exact address_word (by omega)
  have safe : safeBlock W allocOps s := by
    simp [allocOps, safeBlock, safeOp, lower, Op.instruction, Op.eval, Finsupp.update_apply,
      memoryAddresses, operands, a.zero, wu, wv, wf, wn, prod, words, scores, ans]
    omega
  have written : writesIn low allocOps s := by
    simp [allocOps, writesIn, lower, Op.writeAddress, mem_low]
  refine ⟨_, ExactRun.ofBlock allocOps safe written,
    ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    simp [allocOps, evalBlock, lower, Op.eval, Finsupp.update_apply, Request.bases, Request.stop,
      Request.count, a.zero, a.rows, a.cols, a.matrix, a.target, a.u, a.v, a.x, a.y, a.shift, a.sums]

theorem prepare_exact (a : Raw r s) (room : Room r W) (last : r.stop ≤ W.hi) :
    ∃ y, ExactRun W prepare s y 17 low ∧
      SparsePairs.Resident r.bases r.B r.t r.xs r.ys (ActualTags.bitLift r.w) y ∧ Pointers r y := by
  obtain ⟨x, first, score, _, _⟩ := score_exact a room.base
  obtain ⟨b, second, src⟩ := list_exact (a.keep (keep_low first.frame _)) room score
  obtain ⟨y, third, args, ptrs⟩ := alloc_exact src room last
  have path := first.seq (second.seq third)
  have back := a.keep (keep_low path.frame _)
  exact ⟨y, path, ⟨args, back.left, back.right, back.shift, back.matrix, back.target⟩, ptrs⟩

#print axioms score_exact
#print axioms list_exact
#print axioms alloc_exact
#print axioms prepare_exact

end CVPRelease.OrientFork

