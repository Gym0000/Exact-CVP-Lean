import ExactCVP.ReleaseRootPassRead

/-! Loop registers, guard evaluation and the invariant at a trigger boundary. -/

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

/-- The scan index can temporarily lag by one while the just-written row
already includes the trigger. -/
structure Core (p : Bases) (a : Layout u) (side : Fin u → Bool)
    (B k b : ℕ) (hs : List (Hit u)) (m : Memory) : Prop where
  data : Sources p a side m
  rows : m 30 = (u : ℤ)
  stride : m 31 = ((2*u : ℕ) : ℤ)
  unit : m 32 = 1
  idx : m 202 = (k : ℤ)
  quota : m 204 = (b : ℤ)
  ptr : m 205 = ((p.out+3*hs.length : ℕ) : ℤ)
  balance : hs.length + b = B
  cells : Cells p a side k m
  out : WordsAt m p.out (Burst.encode hs)

structure Ready (p : Bases) (a : Layout u) (side : Fin u → Bool)
    (B k b : ℕ) (hs : List (Hit u)) (m : Memory) : Prop extends Core p a side B k b hs m where
  gate : m 33 = Burst.gate u k b

theorem Core.keep (st : Core p a side B k b hs m) (sp : Space w p u B)
    (fr : SameOutside regs m v)
    (saved : ∀ q : ℕ, (30 ≤ q ∧ q ≤ 32) ∨ q = 202 ∨ q = 204 ∨ q = 205 → v q = m q) :
    Core p a side B k b hs v := by
  have bal := st.balance
  exact ⟨st.data.keep sp (fr.mono regs_sub), (saved _ (by decide)).trans st.rows,
    (saved _ (by decide)).trans st.stride, (saved _ (by decide)).trans st.unit,
    (saved _ (by decide)).trans st.idx, (saved _ (by decide)).trans st.quota,
    (saved _ (by decide)).trans st.ptr, bal, st.cells.low sp.tmpHigh fr,
    sp.preserve (by omega : hs.length ≤ B) (fr.mono Finset.subset_union_left)
      (Burst.encode_length _) st.out⟩

theorem Ready.ctrl (st : Ready p a side B k b hs m) (sp : Space w p u B) :
    Ready p a side B k b hs (m.update ctl 1) := by
  have fr := (SameOutside.refl regs m).update ctrl_mem (1 : ℤ)
  refine ⟨st.toCore.keep sp fr ?_, ?_⟩
  · intro q hq
    have ne : q ≠ ctl := by change q ≠ 256; omega
    simp [ne]
  · simpa [show ctl = 256 from rfl] using st.gate

theorem test_exact (sp : Space w p u B) (hk : k ≤ u) (st : Core p a side B k b hs m) :
    Exact w (block test) m 3 {33} (Ready p a side B k b hs) := by
  have hu := sp.count
  have hb : b ≤ w.hi := by have := st.balance; have := sp.quota; omega
  have room := sp.room
  have wd : bits ((u : ℤ) - k) ≤ (w.env 0).width := by
    rw [← Int.natCast_sub hk]
    exact address_word (by omega)
  have wf : bits (((u : ℤ) - k) / ((u : ℤ) - k)) ≤ (w.env 0).width := by
    rw [Slots.gap_bit]
    split
    · exact Nat.zero_le _
    · exact address_word (i := 1) (by omega)
  have raw : Exact w (block test) m 3 {33} (fun z => z 33 = Burst.gate u k b) := by
    apply Exact.block
    · simp [test, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
        memoryAddresses, operands, Finsupp.update_apply, st.rows, st.idx, st.quota, wd, wf]
      repeat' apply And.intro
      all_goals first | exact addrWidth (by omega) | omega
    · simp [test, writesIn, Named.Op.lower, Op.writeAddress]
    · simp [test, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, st.rows, st.idx,
        st.quota, Burst.gate, Slots.gap_bit]
  refine raw.mono (Finset.Subset.refl _) ?_
  intro v fr gate
  exact ⟨st.keep sp (fr.mono (by simp [mem_regs])) (fun q hq =>
    fr _ (by rw [Finset.mem_singleton]; omega)),gate⟩

theorem setup_exact (sp : Space w p u B) (data : Input p a side B m)
    (c : Cells p a side 0 m) :
    Exact w (block setup) m 6 (rg 30 3 ∪ {202,205}) (Core p a side B 0 B []) := by
  have room := sp.room
  have hu := sp.count
  have out := sp.outEnd
  have raw : Exact w (block setup) m 6 (rg 30 3 ∪ {202,205}) (fun z =>
      z 30 = (u : ℤ) ∧ z 31 = ((2*u : ℕ) : ℤ) ∧ z 32 = 1 ∧ z 202 = 0 ∧ z 205 = (p.out : ℤ)) := by
    apply Exact.block
    · simp [setup, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
        memoryAddresses, operands, Finsupp.update_apply, data.rows, data.out]
      repeat' apply And.intro
      all_goals first | exact addrWidth (by omega) | omega
    · simp [setup, writesIn, Named.Op.lower, Op.writeAddress]
    · simp [setup, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
        data.rows, data.out, two_mul]
  refine raw.mono (Finset.Subset.refl _) ?_
  rintro v fr ⟨rows,stride,unit,idx,ptr⟩
  have sub : rg 30 3 ∪ {202,205} ⊆ regs := by decide
  exact ⟨data.toSources.keep sp (fr.mono (sub.trans regs_sub)), rows, stride, unit, idx,
    (fr _ (by simp)).trans data.quota, ptr, Nat.zero_add _, c.low sp.tmpHigh (fr.mono sub),
    wordsAt_nil _ _⟩

theorem move_exact (sp : Space w p u B) (idx : m 202 = (i.val : ℤ)) (unit : m 32 = 1) :
    Exact w (block move) m 1 {202} (fun z => z 202 = ((i.val+1 : ℕ) : ℤ)) := by
  have room := sp.room
  have hu := sp.count
  apply Exact.block
  · simp [move, safeBlock, safeOp, Named.Op.lower, Op.instruction,
      memoryAddresses, operands, unit, idx]
    repeat' apply And.intro
    all_goals first | exact addrWidth (by omega) | omega
  · simp [move, writesIn, Named.Op.lower, Op.writeAddress]
  · simp [move, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, idx, unit]

end CVPRelease.RootPass
