import ExactCVP.ReleaseTinyChooseCode

/-!
# Paid entry and exit blocks

Both blocks use the real instruction semantics. The count is positive, so
the coefficient interval bounds the stride even when the matrix has no
rows. No positivity condition on the stride is needed.
-/

namespace CVPRelease.TinyChoose

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)
open Edge (RowAt ExactRun)
open ScoreRAM (TableInput TableLayout scores scoreWidth)

variable {m n k p q a out w : ℕ} {s : LinftySVP.Algorithm.Memory} {W : Window}
  {X : IntTable m n} {y : Fin m → ℤ} {Z : IntTable k n}

/-- Load the scoring descriptor from the seven handoff registers.
The computed intermediate memories have no precondition on register 25. -/
theorem adapt_exact (pos : 0 < k) (l : Layout p q a out m n k) (top : out+k ≤ W.hi)
    (h : Handoff p q a out X y Z s) :
    ∃ b, ExactRun W (block adaptOps) s b 5 (writes out k) ∧ TableInput p q a out X y Z b := by
  have lay := l.scoring top
  have room := lay.room
  have xe := lay.xEnd
  have ye := lay.vEnd
  have ze := lay.zEnd
  have stride := Nat.le_mul_of_pos_left n pos
  have wm : LinftySVP.Algorithm.addressBits m ≤ (W.env 0).width := address_word (i := m) (by omega)
  have wn : LinftySVP.Algorithm.addressBits n ≤ (W.env 0).width := address_word (i := n) (by omega)
  have wp : LinftySVP.Algorithm.addressBits p ≤ (W.env 0).width := address_word (i := p) (by omega)
  have wq : LinftySVP.Algorithm.addressBits q ≤ (W.env 0).width := address_word (i := q) (by omega)
  have one : LinftySVP.Algorithm.bits (1 : ℤ) ≤ (W.env 0).width :=
    address_word (i := 1) (by omega)
  have safe : safeBlock W adaptOps s := by
    simp [adaptOps, safeBlock, safeOp, Named.Op.lower,
      LinftySVP.Algorithm.Structured.Op.instruction, LinftySVP.Algorithm.Structured.Op.eval,
      operands, memoryAddresses, Finsupp.update_apply, h.ports.rows, h.ports.cols,
      h.ports.matrix, h.ports.target, wm, wn, wp, wq, one]
    omega
  have wr : writesIn (writes out k) adaptOps s := by
    simp [adaptOps, writesIn, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.writeAddress,
      mem_writes]
  have path := ExactRun.ofBlock adaptOps safe wr
  have keep := h.keep l path.frame
  refine ⟨_, path, ⟨⟨?_, ?_, ?_, ?_, keep.ports.coeff⟩, keep.ports.count, keep.ports.scores⟩,
    keep.matrix, keep.target, keep.coeff⟩
  all_goals simp [adaptOps, evalBlock, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval,
    Finsupp.update_apply, h.ports.rows, h.ports.cols, h.ports.matrix, h.ports.target]

/-- The multiplication uses the ID actually in 33. The sole intermediate
product is an offset within the resident coefficient interval. -/
theorem publish_exact {i : Fin k} (lay : TableLayout W p q a out m n k)
    (args : ScoreRAM.TableArgs p q a out m n k s) (id : s 33 = (i.val : ℤ)) :
    ∃ b, ExactRun W (block publishOps) s b 3 {202, 204} ∧
      b 202 = ((a+i.val*n : ℕ) : ℤ) ∧ b 204 = ((out+k : ℕ) : ℤ) := by
  have room := lay.room
  have row := (lay.select i).zEnd
  have endScore := lay.outEnd
  have wn : LinftySVP.Algorithm.addressBits n ≤ (W.env 0).width := address_word (i := n) (by omega)
  have wa : LinftySVP.Algorithm.addressBits a ≤ (W.env 0).width := address_word (i := a) (by omega)
  have wi : LinftySVP.Algorithm.addressBits i.val ≤ (W.env 0).width :=
    address_word (i := i.val) (by omega)
  have wo : LinftySVP.Algorithm.addressBits out ≤ (W.env 0).width :=
    address_word (i := out) (by omega)
  have wk : LinftySVP.Algorithm.addressBits k ≤ (W.env 0).width := address_word (i := k) (by omega)
  have offset : LinftySVP.Algorithm.bits ((i.val : ℤ)*n) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul]
    exact address_word (by omega)
  have safe : safeBlock W publishOps s := by
    simp [publishOps, safeBlock, safeOp, Named.Op.lower,
      LinftySVP.Algorithm.Structured.Op.instruction, LinftySVP.Algorithm.Structured.Op.eval,
      operands, memoryAddresses, Finsupp.update_apply, id, args.cols, args.coeff,
      args.dest, args.count, wi, wn, wa, offset, wo, wk]
    omega
  have wr : writesIn ({202, 204} : Finset ℕ) publishOps s := by
    simp [publishOps, writesIn, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.writeAddress]
  refine ⟨_, ExactRun.ofBlock publishOps safe wr, ?_, ?_⟩
  all_goals simp [publishOps, evalBlock, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval,
    Finsupp.update_apply, id, args.cols, args.coeff, args.dest, args.count]

/-- The physical result for any nonempty table, before using its provenance. -/
structure Physical (p q a out w : ℕ) (X : IntTable m n) (y : Fin m → ℤ) (Z : IntTable k n)
    (b : LinftySVP.Algorithm.Memory) : Prop where
  input : Handoff p q a out X y Z b
  cache : RowAt b out (scores X y Z)
  bound : ∀ i : Fin k, LinftySVP.Algorithm.bits (b (out+i.val)) ≤ scoreWidth w m n
  free : b 204 = ((out+k : ℕ) : ℤ)
  winner : ∃ i : Fin k, ScoreRAM.Best (scores X y Z) k i ∧ b 33 = (i.val : ℤ) ∧
    b 220 = scores X y Z i ∧ b 202 = ((a+i.val*n : ℕ) : ℤ) ∧ RowAt b (a+i.val*n) (Z i)

/-- Exact composition through the actual scoring text, including its
first-minimum loop. No score or minimum is supplied at entry. -/
theorem physical_exact (pos : 0 < k) (l : Layout p q a out m n k) (top : out+k ≤ W.hi)
    (h : Handoff p q a out X y Z s) (hw : measured s p q a m n k ≤ w)
    (wide : scoreWidth w m n + 1 ≤ (W.env 0).width) :
    ∃ b, ExactRun W text s b (ticks m n k) (writes out k) ∧ Physical p q a out w X y Z b := by
  have lay := l.scoring top
  obtain ⟨hx, hy, hz⟩ := h.fits hw
  obtain ⟨v, init, ready⟩ := adapt_exact pos l top h
  obtain ⟨u, select, res⟩ := ScoreRAM.select_exact pos lay ready hx hy hz wide
  obtain ⟨i, win, id, val⟩ := res.winner
  obtain ⟨b, put, ptr, free⟩ := publish_exact lay res.input.args id
  have sub : ({202, 204} : Finset ℕ) ⊆ writes out k := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rw [mem_writes]
    omega
  have path : ExactRun W text s b (ticks m n k) (writes out k) :=
    (init.seq (select.enlarge Finset.subset_union_left)).seq (put.enlarge sub)
  have data := h.keep l path.frame
  have stay (j : Fin k) : b (out+j.val) = u (out+j.val) :=
    put.frame _ (by have := l.high; simp; omega)
  refine ⟨b, path, data, fun j => (stay j).trans (res.values j), ?_, free, i, win,
    (put.frame 33 (by decide)).trans id, (put.frame 220 (by decide)).trans val, ptr,
    data.coeff i⟩
  intro j
  rw [stay j]
  exact res.bound j

#print axioms adapt_exact
#print axioms publish_exact
#print axioms physical_exact

end CVPRelease.TinyChoose
