import ExactCVP.ReleaseShearRAMData

/-! # Signed products and transposed column scan -/

namespace CVPRelease.ShearRAM

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

variable {n w : ℕ} {W : Window} {p : Pointers} {x : Row n} {m u : Memory}

theorem product_sub : rg 51 5 ⊆ bankSet 60 := by
  intro a ha
  rw [mem_rg] at ha
  rw [mem_bankSet]
  omega

theorem address_run (b : Bounds W p x w) (d : Active p x m) (l j : Fin n)
    (left : m 50 = (l.val : ℤ)) (right : m 62 = (j.val : ℤ)) :
    Runs W (block indexOps) m 4 (rg 51 5) (fun u =>
      u 51 = ((p.line+l.val : ℕ) : ℤ) ∧ u 52 = ((p.matrix+(l.val*n+j.val) : ℕ) : ℤ)) := by
  have wr : writesIn (rg 51 5) indexOps m := by
    simp [indexOps, writesIn, writeAddress, Named.Op.lower]
  refine Runs.block indexOps ?_ wr ⟨?_, ?_⟩
  · have room := b.layout.room
    have row := b.layout.line.top
    have mat := b.layout.matrix.top
    have off := index_lt l j
    have a := address_word (w := W) (show p.line ≤ W.hi by omega)
    have t := address_word (w := W) (show p.matrix ≤ W.hi by omega)
    have i := address_word (w := W) (show l.val ≤ W.hi by omega)
    have k := address_word (w := W) (show j.val ≤ W.hi by omega)
    have cnt := address_word b.layout.len
    have stride := address_word (w := W) (show l.val*n ≤ W.hi by omega)
    have entry := address_word (w := W) (show l.val*n+j.val ≤ W.hi by omega)
    simp at a t i k cnt stride entry
    simp [indexOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, memoryAddresses,
      operands, Finsupp.update_apply, left, right, d.linePtr, d.count, d.base]
    omega
  all_goals simp [indexOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
    left, right, d.linePtr, d.count, d.base]

theorem product_load (b : Bounds W p x w) (d : Active p x m) (l j : Fin n)
    (left : m 51 = ((p.line+l.val : ℕ) : ℤ))
    (right : m 52 = ((p.matrix+(l.val*n+j.val : ℕ) : ℕ) : ℤ)) :
    Runs W (block productOps) m 3 (rg 51 5) (fun u => u 55 = x.L l * x.T l j) := by
  have hi := b.layout.matrix.high
  have sep : ∀ {a : ℕ}, a ≤ 55 → p.matrix+(l.val*n+j.val) ≠ a := by intro a ha; omega
  have la : ((p.line : ℤ) + l.val).toNat = p.line+l.val := by omega
  have ta : ((p.matrix : ℤ) + ((l.val : ℤ)*n+j.val)).toNat = p.matrix+(l.val*n+j.val) := by
    rw [← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_add, Int.toNat_natCast]
  have get := CenterRAM.coord_fields.mp d.line l
  have read := d.toData.read l j
  have wr : writesIn (rg 51 5) productOps m := by
    simp [productOps, writesIn, writeAddress, Named.Op.lower]
  refine Runs.block productOps ?_ wr ?_
  · have room := b.layout.room
    have row := b.layout.line.top
    have mat := b.layout.matrix.top
    have off := index_lt l j
    have a := address_word (w := W) (show p.line+l.val ≤ W.hi by omega)
    have t := address_word (w := W) (show p.matrix+(l.val*n+j.val) ≤ W.hi by omega)
    have wl := (b.fits.line l).trans b.small
    have wt := (b.fits.matrix l j).trans b.small
    simp at a t
    simp (disch := decide) [productOps, safeBlock, safeOp, Named.Op.lower, instruction, eval,
      memoryAddresses, operands, Finsupp.update_apply, left, right, la, ta, sep, get, read]
    omega
  · simp (disch := decide) [productOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      left, right, la, ta, sep, get, read]

/-- Both indices are taken from registers. The matrix pointer is advanced
by a multiple of n for l, and by one word per unit of j. -/
theorem product_run (b : Bounds W p x w) (d : Active p x m) (l j : Fin n)
    (left : m 50 = (l.val : ℤ)) (right : m 62 = (j.val : ℤ)) :
    Runs W productText m 7 (rg 51 5) (fun u => u 55 = x.L l * x.T l j) :=
  (address_run b d l j left right).seq_same fun _ fr h =>
    product_load b (d.keep b.layout (by decide : 60 ≤ 70) (fr.mono product_sub)) l j h.1 h.2

structure DotInv (p : Pointers) (x : Row n) (j : Fin n) (a : ℕ) (m : Memory) : Prop where
  data : Active p x m
  count : m 50 = (a : ℤ)
  column : m 62 = (j.val : ℤ)
  one : m 64 = 1
  value : m 20 = sumAt x j a

theorem DotInv.transfer {j : Fin n} {a : ℕ} (d : DotInv p x j a m) (b : Layout W n p) :
    DotInv p x j a (m.update ctl 1) := by
  have fr := SameOutside.update_singleton m ctl 1
  refine ⟨d.data.keep b (by decide : 60 ≤ 70)
    (fr.mono (Finset.singleton_subset_iff.mpr (control 60))), ?_, ?_, ?_, ?_⟩
  all_goals simp [Finsupp.update_apply, show ctl = 256 from rfl, d.count, d.column, d.one, d.value]

theorem dot_init (b : Bounds W p x w) (d : Active p x m) (j : Fin n)
    (col : m 62 = (j.val : ℤ)) (one : m 64 = 1) :
    Runs W (block dotInit) m 2 (bankSet 60) (DotInv p x j n) := by
  have wr : writesIn (bankSet 60) dotInit m := by
    simp [dotInit, writesIn, writeAddress, Named.Op.lower]
  refine Runs.block dotInit ?_ wr ⟨d.keep b.layout (by decide) (evalBlock_frame wr), ?_, ?_, ?_, ?_⟩
  · have room := b.layout.room
    have cnt := address_word b.layout.len
    simp at cnt
    simp [dotInit, safeBlock, safeOp, Named.Op.lower, instruction, eval,
      memoryAddresses, operands, Finsupp.update_apply, d.count]
    omega
  all_goals simp [dotInit, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, col, one,
    d.count, sumAt, CenterRAM.doneSet_end]

theorem decrement (b : Bounds W p x w) (l j : Fin n) (d : DotInv p x j (l.val+1) m) :
    Runs W (block decOps) m 1 (rg 50 1) (fun u => u 50 = (l.val : ℤ)) := by
  have wr : writesIn (rg 50 1) decOps m := by
    simp [decOps, writesIn, writeAddress, Named.Op.lower]
  refine Runs.block decOps ?_ wr ?_
  · have room := b.layout.room
    have cnt := address_word (w := W) (show l.val+1 ≤ W.hi from l.isLt.trans_le b.layout.len)
    have one : 1 ≤ (W.env 0).width := by simp [Window.env]
    simp at cnt
    simp [decOps, safeBlock, safeOp, Named.Op.lower, instruction, memoryAddresses,
      operands, d.count, d.one]
    omega
  · simp [decOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, d.count, d.one]

theorem accumulate (b : Bounds W p x w) (l j : Fin n) (d : Active p x m)
    (cnt : m 50 = (l.val : ℤ)) (col : m 62 = (j.val : ℤ)) (one : m 64 = 1)
    (acc : m 20 = sumAt x j (l.val+1)) (term : m 55 = x.L l * x.T l j) :
    Runs W (block accOps) m 1 (bankSet 60) (DotInv p x j l.val) := by
  have wr : writesIn (bankSet 60) accOps m := by
    simp [accOps, writesIn, writeAddress, Named.Op.lower]
  refine Runs.block accOps ?_ wr ⟨d.keep b.layout (by decide) (evalBlock_frame wr), ?_, ?_, ?_, ?_⟩
  · have room := b.layout.room
    have ws := (b.fits.sum j (l.val+1)).trans b.word
    have wt := (b.fits.mul l j).trans (le_trans (by unfold width; omega) b.word)
    simp [accOps, safeBlock, safeOp, Named.Op.lower, instruction, memoryAddresses,
      operands, acc, term]
    omega
  all_goals simp [accOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, cnt, col, one,
    acc, term, sum_step x l j]

theorem dot_round (b : Bounds W p x w) (l j : Fin n) (d : DotInv p x j (l.val+1) m) :
    Runs W dotBody m 9 (bankSet 60) (DotInv p x j l.val) := by
  have sub : rg 50 1 ⊆ bankSet 60 := by simp
  refine thenRun (j := 7+1) (decrement b l j d) sub ?_
  intro u f cnt
  have du := d.data.keep b.layout (by decide : 60 ≤ 70) (f.mono sub)
  have col := (f 62 (by simp)).trans d.column
  refine thenRun (j := 1) (product_run b du l j cnt col) product_sub ?_
  intro v g prod
  exact accumulate b l j (du.keep b.layout (by decide : 60 ≤ 70) (g.mono product_sub))
    ((g 50 (by simp)).trans cnt) ((g 62 (by simp)).trans col)
    ((g 64 (by simp)).trans ((f 64 (by simp)).trans d.one))
    ((g 20 (by simp)).trans ((f 20 (by simp)).trans d.value)) prod

/-- Compute the dot product in 20, with no assumption on its previous contents. -/
theorem dot_run (b : Bounds W p x w) (d : Active p x m) (j : Fin n)
    (col : m 62 = (j.val : ℤ)) (one : m 64 = 1) :
    Runs W dotText m (dotTicks n) (bankSet 60) (fun u => u 20 = x.dot j) := by
  unfold dotText dotTicks
  apply (dot_init b d j col one).seq_same
  intro u _ c
  have loop := Runs.countdown (r := r[50]) (body := dotBody) (ticks := 9)
    (I := DotInv p x j) b.layout.room (control 60) b.layout.len c
    (fun _ _ h => h.count) (fun _ _ h => h.transfer b.layout)
    (fun l _ hl h => dot_round b ⟨l,hl⟩ j h)
  exact loop.result fun _ _ h => h.value.trans (sum_end x j)

#print axioms product_run
#print axioms dot_run
end CVPRelease.ShearRAM
