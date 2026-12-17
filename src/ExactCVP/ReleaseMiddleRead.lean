import ExactCVP.ReleaseMiddleControl

/-! Load by original ID and determine whether this side has arrived before. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Middle

open Chronology
open Slots (Exact)

variable {w : Window} {u n k j : ℕ} {p : Bases} {m v : Memory}
    {a : Layout u} {side : Fin u → Bool} {s : Bank u} {hs : List (Hit u)}
    {i x y : Fin u} {b : Bool}

theorem addrWidth {q : ℕ} (h : q ≤ w.hi) : addressBits q ≤ (w.env 0).width := address_word h

theorem fetch_exact (sp : Space w p u) (data : Input p a side m) (idx : m 20 = (i.val : ℤ)) :
    Exact w (block fetch) m 4 (rg 24 2)
      (fun z => z 24 = ((a.addr i).val : ℤ) ∧ z 25 = ((side i).toNat : ℤ)) := by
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

theorem locate_exact (sp : Space w p u) (tmp : m 221 = (p.tmp : ℤ)) (rows : m 202 = (u : ℤ))
    (key : m 24 = (x.val : ℤ)) (flag : m 25 = (b.toNat : ℤ)) :
    Exact w (block locate) m 5 (rg 26 2 ∪ {24})
      (fun z => z 26 = (slot p x b : ℤ) ∧ z 27 = (slot p x (!b) : ℤ)) := by
  have high := sp.tmpHigh
  have top := sp.tmpEnd
  apply Exact.block
  · cases b <;>
      simp [locate, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
        memoryAddresses, operands, Finsupp.update_apply, tmp, rows, key, flag]
    all_goals repeat' apply And.intro
    all_goals first | exact addrWidth (by omega) | omega
  · simp [locate, writesIn, Named.Op.lower, Op.writeAddress]
  · cases b <;>
      simp [locate, slot, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
        tmp, rows, key, flag] <;> omega

def fresh (o : Option (Fin u)) : ℕ := if o = none then 1 else 0

theorem guard_value (o : Option (Fin u)) :
    1 - (encode o : ℤ) / (encode o : ℤ) = (fresh o : ℤ) := by
  cases o with
  | none => simp [encode, fresh]
  | some i =>
    have pos : (encode (some i) : ℤ) ≠ 0 := by simp [encode]; omega
    rw [Int.ediv_self pos]
    simp [fresh]

theorem probe_exact (sp : Space w p u) (cells : Cells p s m) (unit : m 23 = 1)
    (ptr : m 26 = (slot p x b : ℤ)) :
    Exact w (block probe) m 3 {28}
      (fun z => z 28 = (fresh (lane (s x) b) : ℤ)) := by
  have top := sp.tmpEnd
  have high := sp.tmpHigh
  have ⟨lo,hi⟩ := mem_rg.mp (slot_mem p x b)
  have enc := encode_le (lane (s x) b)
  have gap := guard_value (lane (s x) b)
  have val : (encode (lane (s x) b) : ℤ) / (encode (lane (s x) b) : ℤ) =
      1 - (fresh (lane (s x) b) : ℤ) := by omega
  have small : fresh (lane (s x) b) ≤ 1 := by unfold fresh; split <;> decide
  apply Exact.block
  · simp [probe, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, ptr, cells x b, unit, val]
    repeat' apply And.intro
    all_goals first | exact addrWidth (by omega) | omega
  · simp [probe, writesIn, Named.Op.lower, Op.writeAddress]
  · simp [probe, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      ptr, unit, cells x b, gap]

structure Probed (p : Bases) (x : Fin u) (b : Bool) (c : First u) (m : Memory) : Prop where
  flag : m 25 = (b.toNat : ℤ)
  own : m 26 = (slot p x b : ℤ)
  other : m 27 = (slot p x (!b) : ℤ)
  test : m 28 = (fresh (lane c b) : ℤ)

theorem inspect_exact (sp : Space w p u) (data : Input p a side m) (pos : Groups.Position i.val j m)
    (cells : Cells p s m) :
    Exact w inspect m 12 (rg 24 5) (Probed p (a.addr i) (side i) (s (a.addr i))) := by
  refine (fetch_exact sp data pos.idx).seq (j := 5+3) (rg_mono (by decide)) ?_
  rintro v fv ⟨key,flag⟩
  have tmp := (fv _ (by simp)).trans data.tmp
  have rows := (fv _ (by simp)).trans data.rows
  have sub : rg 26 2 ∪ {24} ⊆ rg 24 5 := by
    exact Finset.union_subset (rg_subset (by decide) (by decide)) (by simp)
  refine (locate_exact sp tmp rows key flag).seq (j := 3) sub ?_
  rintro z fz ⟨own,other⟩
  have small : rg 24 5 ⊆ regs := by
    intro q hq
    rw [mem_regs]
    have := mem_rg.mp hq
    omega
  have frame := (fv.mono (rg_mono (show 2 ≤ 5 by decide))).trans (fz.mono sub)
  have unit := (frame _ (by simp)).trans pos.unit
  have slots := cells.keep sp.tmpHigh (frame.mono small)
  refine (probe_exact sp slots unit own).mono (by simp) ?_
  intro r fr test
  exact ⟨(fr _ (by simp)).trans ((fz _ (by simp)).trans flag), (fr _ (by simp)).trans own,
    (fr _ (by simp)).trans other, test⟩

end CVPRelease.Middle
