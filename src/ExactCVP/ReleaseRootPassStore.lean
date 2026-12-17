import ExactCVP.ReleaseRootPassAppend

/-! The load, address calculation and two indirect stores after a burst. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.RootPass

open Chronology
open Slots (Exact)
open Middle (Bases byHome slot)

variable {w : Window} {u B b k j n : ℕ} {p : Bases} {m v : Memory}
    {a : Layout u} {side : Fin u → Bool} {f : Fin u → ℕ}
    {i l x y : Fin u} {d e : Bool} {hs : List (Hit u)}

open Middle (addrWidth)

theorem target_exact (sp : Space w p u B) (r : Ranks a f) (c : Cells p a side i.val m)
    (ptr : m 26 = (own p a side i : ℤ)) (stride : m 31 = ((2*u : ℕ) : ℤ)) :
    Exact w (block target) m 3 (rg 28 2)
      (fun z => z 28 = (used a side i : ℤ) ∧ z 29 = (dest p a side i : ℤ)) := by
  have high := sp.tmpHigh
  have top := sp.tmpEnd
  obtain ⟨lo,hi⟩ := own_bounds p a side i
  have cnt : m (own p a side i) = (used a side i : ℤ) := c.counts i (side i)
  have size : used a side i < u := by
    have := r.free side i
    unfold used
    omega
  have eq : dest p a side i = own p a side i + 2*u + used a side i := rfl
  apply Exact.block
  · simp [target, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, ptr, stride, cnt]
    repeat' apply And.intro
    all_goals first | exact addrWidth (by omega) | omega
  · simp [target, writesIn, Named.Op.lower, Op.writeAddress]
  · simp [target, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, ptr, stride, cnt, eq]

theorem push_exact (sp : Space w p u B) (r : Ranks a f) (idx : m 202 = (i.val : ℤ))
    (unit : m 32 = 1) (ptr : m 26 = (own p a side i : ℤ))
    (cnt : m 28 = (used a side i : ℤ)) (addr : m 29 = (dest p a side i : ℤ)) :
    Exact w (block push) m 3 (touch p a side i)
      (fun z => z (own p a side i) = ((used a side i+1 : ℕ) : ℤ) ∧
        z (dest p a side i) = (i.val : ℤ)) := by
  have high := sp.tmpHigh
  have top := sp.tmpEnd
  obtain ⟨lo,hi⟩ := own_bounds p a side i
  obtain ⟨lo',hi'⟩ := dest_bounds r p side i
  have small : used a side i < u := by
    have := r.free side i
    unfold used
    omega
  have ne (q : ℕ) (hq : q ≤ 256) : q ≠ dest p a side i := by omega
  have diff : dest p a side i ≠ 28 := by omega
  have sep : dest p a side i ≠ own p a side i := by omega
  apply Exact.block
  · simp [push, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, ptr, addr, idx, unit, cnt, ne]
    repeat' apply And.intro
    all_goals first | exact addrWidth (by omega) | omega
  · simp [push, writesIn, Named.Op.lower, Op.writeAddress, Op.eval, Finsupp.update_apply,
      addr, ptr, ne, touch]
  · simp [push, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, ptr, addr,
      idx, unit, cnt, ne, diff, sep]

theorem record_exact (sp : Space w p u B) (r : Ranks a f) (c : Cells p a side i.val m)
    (idx : m 202 = (i.val : ℤ)) (unit : m 32 = 1) (ptr : m 26 = (own p a side i : ℤ))
    (stride : m 31 = ((2*u : ℕ) : ℤ)) :
    Exact w record m 6 (touch p a side i) (Cells p a side (i.val+1)) := by
  have sub : rg 28 2 ⊆ touch p a side i := by
    intro q h
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
  refine (target_exact sp r c ptr stride).seq (j := 3) sub ?_
  rintro v fr ⟨cnt,addr⟩
  refine (push_exact sp r ((fr _ (by simp)).trans idx) ((fr _ (by simp)).trans unit)
    ((fr _ (by simp)).trans ptr) cnt addr).mono (Finset.Subset.refl _) ?_
  rintro z fz ⟨count,here⟩
  exact c.push r sp.tmpHigh ((fr.mono sub).trans fz) count here

end CVPRelease.RootPass
