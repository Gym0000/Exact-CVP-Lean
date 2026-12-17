import ExactCVP.ReleaseBurstGuard

/-! Single-load partner selection and the one-word store used three times.
The signed difference of two nonnegative IDs needs no wider word. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Burst

variable {w : Window} {u p m B q k n : ℕ} {right : Bool} {i j : Fin u}
variable {a v : Memory} {row : Array (Fin u)} {xs : List (Fin u)}

theorem fetch_checked (high : 256 < p) (bound : p+k < w.hi)
    (wide : j.val.size ≤ (w.env 0).width) (base : a 200 = (p : ℤ))
    (count : a 20 = (k : ℤ)) (id : a (p+k) = (j.val : ℤ)) :
    Checked w (block fetch) a [.other,.read (p+k)] {23} (fun v => v 23 = (j.val : ℤ)) := by
  have wp : addressBits p ≤ (w.env 0).width := address_word (by omega)
  have wk : addressBits k ≤ (w.env 0).width := address_word (by omega)
  have wa : bits ((p : ℤ)+k) ≤ (w.env 0).width := by simpa using address_word bound.le
  have wj : addressBits j.val ≤ (w.env 0).width := wide
  have addr : ((p : ℤ)+k).toNat = p+k := by omega
  have diff : p+k ≠ 23 := by omega
  apply Checked.block
  · simp [LocalOps, fetch, Named.Op.lower, Op.instruction, Accounts, readCells, LocalReg, Slots.observe]
  · simp [fetch, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, memoryAddresses,
      operands, Finsupp.update_apply, base, count, addr, diff, id, wp, wk, wa, wj]
    omega
  · simp [fetch, writesIn, Named.Op.lower, Op.writeAddress]
  · simp [fetch, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, base, count, addr,
      diff, id]
  · simp [fetch, Slots.blockAccess, Slots.observe, Named.Op.lower, Op.eval, Op.instruction,
      Finsupp.update_apply, base, count, addr]

theorem diff_width {x y W : ℕ} (hx : x.size ≤ W) (hy : y.size ≤ W) :
    bits ((x : ℤ) - y) ≤ W := by
  change ((x : ℤ) - y).natAbs.size ≤ W
  rcases le_total x y with le | le
  · exact (Nat.size_le_size (show ((x : ℤ) - y).natAbs ≤ y by omega)).trans hy
  · exact (Nat.size_le_size (show ((x : ℤ) - y).natAbs ≤ x by omega)).trans hx

theorem orient_checked (room : 256 < w.hi)
    (wi : i.val.size ≤ (w.env 0).width) (wj : j.val.size ≤ (w.env 0).width)
    (incoming : a 202 = (i.val : ℤ)) (side : a 203 = (right.toNat : ℤ))
    (loaded : a 23 = (j.val : ℤ)) :
    Checked w (block orient) a [.other,.other,.other,.other] (rg 23 3)
      (fun v => v 25 = ((make right i j).2.1.val : ℤ) ∧ v 23 = ((make right i j).2.2.val : ℤ)) := by
  have hi : addressBits i.val ≤ (w.env 0).width := wi
  have hj : addressBits j.val ≤ (w.env 0).width := wj
  have wd := diff_width wj wi
  have w0 : bits (0 : ℤ) = 0 := rfl
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := address_word (i := 1) (by omega)
  apply Checked.block
  · simp [LocalOps, orient, Named.Op.lower, Op.instruction, Accounts, readCells, LocalReg]
  · cases right <;>
      simp [orient, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, memoryAddresses,
        operands, Finsupp.update_apply, incoming, side, loaded, hi, hj, wd, w0, w1] <;> omega
  · simp [orient, writesIn, Named.Op.lower, Op.writeAddress]
  · cases right <;>
      simp [orient, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, incoming, side,
        loaded, make]
  · rfl

/-- A store reads no previous destination word. Its postcondition includes
the pointer one past that word, which may equal the high endpoint. -/
theorem put_checked {r : Fin 256} {x : ℕ} (localSrc : LocalReg r.val)
    (high : 256 < q) (space : q < w.hi)
    (wide : x.size ≤ (w.env 0).width) (src : a r.val = (x : ℤ))
    (ptr : a 205 = (q : ℤ)) (unit : a 22 = 1) :
    Checked w (block (put r)) a [.write q,.other] {205,q}
      (fun v => v q = (x : ℤ) ∧ v 205 = ((q+1 : ℕ) : ℤ)) := by
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := address_word (i := 1) (by omega)
  have wq : addressBits q ≤ (w.env 0).width := address_word space.le
  have wx : addressBits x ≤ (w.env 0).width := wide
  have d : 205 ≠ q := by omega
  have d' : 22 ≠ q := by omega
  have d'' : q ≠ 205 := by omega
  apply Checked.block
  · simp [LocalOps, put, Named.Op.lower, Op.instruction, Accounts, readCells, localSrc]
    simp [LocalReg]
  · simp [put, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, memoryAddresses,
      operands, Finsupp.update_apply, src, ptr, unit, d, d', wq, wx, w1]
    omega
  · simp [put, writesIn, Named.Op.lower, Op.writeAddress, ptr]
  · simp [put, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, src, ptr, unit,
      d, d', d'']
  · simp [put, Slots.blockAccess, Slots.observe, Named.Op.lower, Op.instruction, ptr]

end CVPRelease.Burst

