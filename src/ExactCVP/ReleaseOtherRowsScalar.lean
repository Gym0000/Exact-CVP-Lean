import ExactCVP.ReleaseOtherRowsCode

/-! # Safety, signed values and exact writes of the coordinate blocks -/

namespace CVPRelease.OtherRows

open LinftySVP.Algorithm (Memory addressBits bits bits_add_bound bits_sub_bound State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (RowAt TableAt Fits FitsTable ExactRun)
open Split (IntTable)

open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

namespace Pass

variable {W : Window} {s : Memory} {w d q j : ℕ} {a b : ℤ}

theorem value_bits (p : Pass) (ha : bits a ≤ w) (hb : bits b ≤ w) :
    bits (p.value a b) ≤ w+2 := by
  cases p
  · rw [value, two_mul]
    exact LabelMaterial.sum_bits ha ha hb
  · rw [value, two_mul]
    exact bits_sub_bound _ _ (ha.trans (Nat.le_succ w)) (bits_add_bound _ _ hb hb)

theorem arithmetic_exact (p : Pass) (room : 256 < W.hi) (wide : w+2 ≤ (W.env 0).width)
    (x : s 235 = a) (y : s 236 = b) (ha : bits a ≤ w) (hb : bits b ≤ w) :
    ∃ z, ExactRun W (block p.arithmetic) s z 2 {235,236} ∧ z 235 = p.value a b := by
  have da := bits_add_bound _ _ ha ha
  have db := bits_add_bound _ _ hb hb
  have safe : safeBlock W p.arithmetic s := by
    cases p <;> simp [arithmetic, safeBlock, safeOp, Named.Op.lower, instruction, eval,
      operands, memoryAddresses, Finsupp.update_apply, x, y] <;> omega
  have wr : writesIn {235,236} p.arithmetic s := by
    cases p <;> simp [arithmetic, writesIn, Named.Op.lower, writeAddress]
  have path := ExactRun.ofBlock _ safe wr
  rw [show p.arithmetic.length = 2 by cases p <;> rfl] at path
  refine ⟨_, path, ?_⟩
  cases p <;> simp [arithmetic, value, evalBlock, Named.Op.lower, eval,
    Finsupp.update_apply, x, y, two_mul]

theorem start_exact (p : Pass) (room : 256 < W.hi) (lim : d ≤ W.hi)
    (one : s 231 = 1) (num : s p.dim.val = (d : ℤ)) :
    ∃ z, ExactRun W (block p.start) s z 1 {238} ∧ z 238 = (d : ℤ) := by
  have wd : addressBits d ≤ (W.env 0).width := address_word lim
  have w1 : bits 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W p.start s := by
    simp [start, safeBlock, safeOp, Named.Op.lower, instruction, operands, memoryAddresses,
      one, num, wd, w1]
    omega
  have wr : writesIn {238} p.start s := by
    simp [start, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_, ExactRun.ofBlock _ safe wr, ?_⟩
  simp [start, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, one, num]

theorem store_exact (p : Pass) (reg : s p.dest.val = (q : ℤ)) (off : s 238 = (j : ℤ))
    (lo : 256 < q+j) (hi : q+j < W.hi) (data : s 235 = a) (wa : bits a ≤ (W.env 0).width) :
    ∃ z, ExactRun W (block p.store) s z 2 {237, q+j} ∧ z (q+j) = a := by
  have wq : addressBits q ≤ (W.env 0).width := address_word (i := q) (by omega)
  have wj : addressBits j ≤ (W.env 0).width := address_word (i := j) (by omega)
  have we : bits ((q : ℤ)+j) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word hi.le
  have eff : ((q : ℤ)+j).toNat = q+j := by omega
  have safe : safeBlock W p.store s := by
    simp [store, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, reg, off, wq, wj, we, eff, data, wa]
    omega
  have wr : writesIn {237,q+j} p.store s := by
    simp [store, writesIn, Named.Op.lower, writeAddress, eval, Finsupp.update_apply, reg, off, eff]
  refine ⟨_, ExactRun.ofBlock _ safe wr, ?_⟩
  simp [store, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, reg, off, eff, data]

#print axioms value
#print axioms arithmetic_exact
#print axioms start_exact
#print axioms store_exact

end Pass
end CVPRelease.OtherRows
