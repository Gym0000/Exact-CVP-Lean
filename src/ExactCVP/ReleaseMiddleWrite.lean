import ExactCVP.ReleaseMiddleRead

/-! The two kinds of data writes during a visit are proved separately.
Claiming a side touches one scratch word. Emission touches one complete
triple at the previous output count. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Middle

open Chronology
open Slots (Exact)

variable {w : Window} {u n k j : ℕ} {p : Bases} {m v : Memory}
    {a : Layout u} {side : Fin u → Bool} {s : Bank u} {hs : List (Hit u)}
    {i x y : Fin u} {b : Bool}

/-- Reset the outer guard, store ID+1, and read the other side. -/
theorem claim_exact (sp : Space w p u) (cells : Cells p s m) (unit : m 23 = 1)
    (idx : m 20 = (i.val : ℤ)) (own : m 26 = (slot p x b : ℤ))
    (other : m 27 = (slot p x (!b) : ℤ)) :
    Exact w (block claim) m 4 (insert (slot p x b) ({24,28,29} : Finset ℕ))
      (fun z => z 28 = 0 ∧ z (slot p x b) = ((i.val+1 : ℕ) : ℤ) ∧
        z 29 = (encode (lane (s x) (!b)) : ℤ)) := by
  have top := sp.tmpEnd
  have high := sp.tmpHigh
  have ⟨lo,hi⟩ := mem_rg.mp (slot_mem p x b)
  have ⟨lo',hi'⟩ := mem_rg.mp (slot_mem p x (!b))
  have enc := encode_le (lane (s x) (!b))
  have reg (q : ℕ) (hq : q ≤ 256) : q ≠ slot p x b := by omega
  have ne (q : ℕ) (hq : q ≤ 256) : slot p x (!b) ≠ q := by omega
  have diff : slot p x b ≠ 29 := by omega
  apply Exact.block
  · simp [claim, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, own, other, unit, idx, reg, ne,
      slot_ne, cells x (!b)]
    repeat' apply And.intro
    all_goals first | exact addrWidth (by omega) | omega
  · simp [claim, writesIn, Named.Op.lower, Op.writeAddress, Op.eval, Finsupp.update_apply, own]
  · simp [claim, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, own, other,
      unit, idx, reg, ne, diff, slot_ne, cells x (!b)]

theorem orderPair_exact (room : 256 < w.hi) (hu : u ≤ w.hi)
    (unit : m 23 = 1) (idx : m 20 = (i.val : ℤ)) (flag : m 25 = (b.toNat : ℤ))
    (partner : m 29 = ((y.val+1 : ℕ) : ℤ)) :
    Exact w (block orderPair) m 8 (rg 29 4)
      (fun z => z 31 = ((orient b i y).2.1.val : ℤ) ∧ z 32 = ((orient b i y).2.2.val : ℤ)) := by
  apply Exact.block
  · cases b <;>
      simp [orderPair, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
        memoryAddresses, operands, Finsupp.update_apply, unit, idx, flag, partner]
    all_goals repeat' apply And.intro
    all_goals first | exact addrWidth (by omega) | omega
  · simp [orderPair, writesIn, Named.Op.lower, Op.writeAddress]
  · cases b <;> simp [orderPair, orient, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      unit, idx, flag, partner]

theorem reserve_exact (sp : Space w p u) (hn : n < u) (ptr : m 209 = (p.out : ℤ))
    (unit : m 23 = 1) (count : m 22 = (n : ℤ)) :
    Exact w (block reserve) m 5 {22,24,29}
      (fun z => z 24 = ((p.out+3*n : ℕ) : ℤ) ∧ z 22 = ((n+1 : ℕ) : ℤ) ∧ z 29 = 0) := by
  have high := sp.outHigh
  have top := sp.outEnd
  apply Exact.block
  · simp [reserve, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, unit, ptr, count]
    repeat' apply And.intro
    all_goals first | exact addrWidth (by omega) | omega
  · simp [reserve, writesIn, Named.Op.lower, Op.writeAddress]
  · simp [reserve, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, unit,
      ptr, count, mul_comm (n : ℤ) 3]

theorem storeHit_exact {q : ℕ} {h : Hit u} (high : 257 < q) (top : q+3 ≤ w.hi)
    (hu : u ≤ w.hi) (ptr : m 24 = (q : ℤ)) (unit : m 23 = 1)
    (idx : m 20 = (h.1.val : ℤ)) (left : m 31 = (h.2.1.val : ℤ))
    (right : m 32 = (h.2.2.val : ℤ)) :
    Exact w (block storeHit) m 5 (insert 24 (rg q 3)) (fun z => Triple z q h) := by
  have a1 : ((q : ℤ)+1).toNat = q+1 := by omega
  have a2 : ((q : ℤ)+1+1).toNat = q+2 := by omega
  have ne (l : ℕ) (hl : l ≤ 256) : l ≠ q := by omega
  have ne' (l : ℕ) (hl : l ≤ 256) : l ≠ q+1 := by omega
  have diff : q ≠ 24 := by omega
  have diff' : q+1 ≠ 24 := by omega
  apply Exact.block
  · simp [storeHit, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, ptr, unit, idx, left, right, ne,
      ne', a1, a2]
    repeat' apply And.intro
    all_goals first | exact addrWidth (by omega) | omega
  · simp [storeHit, writesIn, Named.Op.lower, Op.writeAddress, Op.eval, Finsupp.update_apply,
      ptr, unit, ne, ne', a1, a2]
  · simp [storeHit, Triple, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, ptr,
      unit, idx, left, right, ne, ne', diff, diff', a1, a2]

end CVPRelease.Middle
