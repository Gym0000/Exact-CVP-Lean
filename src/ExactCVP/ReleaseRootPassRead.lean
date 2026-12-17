import ExactCVP.ReleaseRootPassStore

/-! Original-order lookups and the two arguments read from the opposite count lane. -/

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

theorem fetch_exact (sp : Space w p u B) (data : Sources p a side m)
    (idx : m 202 = (i.val : ℤ)) :
    Exact w (block fetch) m 4 {24,203}
      (fun z => z 24 = ((a.addr i).val : ℤ) ∧ z 203 = ((side i).toNat : ℤ)) := by
  have hh := sp.homeHigh
  have he := sp.homeEnd
  have fh := sp.flagsHigh
  have fe := sp.flagsEnd
  have key := a.bounded i
  have bit : (side i).toNat ≤ 1 := by cases side i <;> decide
  have ah : ((p.home : ℤ)+i.val).toNat = p.home+i.val := by omega
  have af : ((p.flags : ℤ)+i.val).toNat = p.flags+i.val := by omega
  have ne : p.home+i.val ≠ 24 := by omega
  have diff (q : ℕ) (hq : q ≤ 256) : p.flags+i.val ≠ q := by omega
  apply Exact.block
  · simp [fetch, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, data.home, data.flags, idx, ah, af,
      ne, diff, data.dictionary i, data.bits i]
    repeat' apply And.intro
    all_goals first | exact addrWidth (by omega) | omega
  · simp [fetch, writesIn, Named.Op.lower, Op.writeAddress]
  · simp [fetch, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, data.home, data.flags,
      idx, ah, af, ne, diff, data.dictionary i, data.bits i, Layout.addr]

theorem locate_exact (sp : Space w p u B) (tmp : m 221 = (p.tmp : ℤ)) (rows : m 30 = (u : ℤ))
    (key : m 24 = (x.val : ℤ)) (flag : m 203 = (d.toNat : ℤ)) :
    Exact w (block locate) m 5 {24,26,27}
      (fun z => z 26 = (slot p x d : ℤ) ∧ z 27 = (slot p x (!d) : ℤ)) := by
  have high := sp.tmpHigh
  have top := sp.tmpEnd
  apply Exact.block
  · cases d <;>
      simp [locate, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
        memoryAddresses, operands, Finsupp.update_apply, tmp, rows, key, flag]
    all_goals repeat' apply And.intro
    all_goals first | exact addrWidth (by omega) | omega
  · simp [locate, writesIn, Named.Op.lower, Op.writeAddress]
  · cases d <;>
      simp [locate, slot, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
        tmp, rows, key, flag] <;> omega

def row (a : Layout u) (side : Fin u → Bool) (i : Fin u) :=
  Burst.opposite (bank a side i.val (a.addr i)) (side i)

def partner (p : Bases) (a : Layout u) (side : Fin u → Bool) (i : Fin u) :=
  base p (a.addr i) (!(side i))

theorem row_size (a : Layout u) (side : Fin u → Bool) (i : Fin u) :
    (row a side i).size = (earlier a side i.val (a.addr i) (!(side i))).length := by
  rw [row, other_bank, List.size_toArray]

theorem probe_exact (sp : Space w p u B) (r : Ranks a f) (c : Cells p a side i.val m)
    (stride : m 31 = ((2*u : ℕ) : ℤ))
    (other : m 27 = (slot p (a.addr i) (!(side i)) : ℤ)) :
    Exact w (block probe) m 2 {200,201} (fun z =>
      z 200 = (partner p a side i : ℤ) ∧ z 201 = ((row a side i).size : ℤ)) := by
  have top := sp.tmpEnd
  have high := sp.tmpHigh
  have ⟨lo,hi⟩ := count_mem p (a.addr i) (!(side i))
  have small := r.length side i.val i (!(side i))
  apply Exact.block
  · simp [probe, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, other, stride, c.counts]
    repeat' apply And.intro
    all_goals first | exact addrWidth (by omega) | omega
  · simp [probe, writesIn, Named.Op.lower, Op.writeAddress]
  · simp [probe, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      stride, other, c.counts, row_size, partner, base]

def prepRegs : Finset ℕ := {24,26,27,200,201,203}

theorem prep_sub : prepRegs ⊆ regs := by
  intro q h
  simp only [prepRegs, Finset.mem_insert, Finset.mem_singleton] at h
  rw [mem_regs]
  omega

theorem prepare_exact (sp : Space w p u B) (r : Ranks a f) (data : Sources p a side m)
    (c : Cells p a side i.val m) (idx : m 202 = (i.val : ℤ))
    (rows : m 30 = (u : ℤ)) (stride : m 31 = ((2*u : ℕ) : ℤ)) :
    Exact w prepare m 11 prepRegs (fun z => z 26 = (own p a side i : ℤ) ∧
      Burst.Fixed (partner p a side i) (row a side i).size i (side i) z) := by
  have sub : ({24,203} : Finset ℕ) ⊆ prepRegs := by simp [prepRegs]
  have loc : ({24,26,27} : Finset ℕ) ⊆ prepRegs := by simp [prepRegs]
  refine (fetch_exact sp data idx).seq (j := 5+2) sub ?_
  rintro v fv ⟨key,flag⟩
  refine (locate_exact sp ((fv _ (by simp)).trans data.tmp) ((fv _ (by simp)).trans rows)
    key flag).seq (j := 2) loc ?_
  rintro z fz ⟨ptr,other⟩
  have fr := (fv.mono sub).trans (fz.mono loc)
  have cells := c.low sp.tmpHigh (fr.mono prep_sub)
  refine (probe_exact sp r cells ((fr _ (by simp [prepRegs])).trans stride) other).mono
    (by decide) ?_
  rintro t ft ⟨addr,len⟩
  exact ⟨(ft _ (by simp)).trans ptr, addr, len,
    (ft _ (by simp)).trans ((fr _ (by simp [prepRegs])).trans idx),
    (ft _ (by simp)).trans ((fz _ (by simp)).trans flag)⟩

end CVPRelease.RootPass
