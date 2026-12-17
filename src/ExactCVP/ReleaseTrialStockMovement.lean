import ExactCVP.ReleaseTrialStockCanonical

/-! # Two physical lengths of the same movement table -/

namespace CVPRelease.TrialStock

open LinftySVP.Algorithm (Memory State Program)
open RSA.RAM.Lib (WordsAt)
open CVP.Parameters (Schedule Cost Fits HasRate cold hot labels)
open Spec (Basis Coeff cvpBits)
open Greedy (Tapes replay)
open Edge (TableAt RowAt)
open TrialTable (coldPairs hotPairs copies total)
open GridSwitch (upperBase next)

variable {m n F X : ℕ} {A B : Basis m n} {t : Fin m → ℚ} {x : Tapes n}
    {us : List (Coeff n)} {c : Schedule} {s : State} {u v : Memory}

open GridArgs (height coldCount hotCount coldRows hotRows)

theorem Canonical.moveHigh (h : Canonical A t x v) : 265 ≤ atReg v 224 := by
  have := h.colsHigh
  have := h.colsEnd
  have := h.changeEnd
  obtain ⟨_,_,_,_⟩ := h.ends
  omega

/-- All movement inputs needed after setup. In particular no further use
is made of the preprocessing divisor. -/
structure Movement (B : Basis m n) (c : Schedule) (us : List (Coeff n)) (v : Memory) : Prop where
  high : 265 ≤ atReg v 224
  room : atReg v 224 + us.length*n ≤ atReg v 131
  length : us.length = hotCount B c
  full : v 105 = (us.length:ℤ)
  level : v 231 = (height B:ℤ)
  counters : GridArgs.Counters c n (height B) v
  rows : TableAt v (atReg v 224) us.get

theorem movement (h : TrialTable.Ready c A t x us s) (fr : Frame (atReg s.mem 212) s.mem v)
    (hi : 265 ≤ atReg v 224) : Movement (replay A x n).basis c us v := by
  obtain ⟨g,_,room,data⟩ := h.rows.registers
  have len := h.rows.samples.fullLength
  have size : us.length = hotCount (replay A x n).basis c := len.trans (atReg_eq g.input.total)
  have hold := fr.port
  have ptr := fr.reg 224 (by decide)
  have arr := fr.reg 131 (by decide)
  refine ⟨hi,by rw [ptr,arr]; exact room,size,?_,(hold _ (by decide)).trans g.input.level,?_,?_⟩
  · rw [size]
    exact (hold _ (by decide)).trans g.input.total
  · have a := g.counters
    cases a
    constructor <;> apply Eq.trans (hold _ (by decide)) <;> assumption
  · rw [ptr] at hi ⊢
    have top : (s.mem 131).toNat ≤ atReg s.mem 212 := by
      rw [atReg_eq h.image.out.next]
      exact (GridSwitch.nextBound ..).1.trans (Nat.le_add_right ..)
    intro i j
    have := Edge.flat_bound i j
    change 265 ≤ (s.mem 224).toNat at hi
    exact (fr.high _ (by unfold atReg; omega) (by unfold atReg at *; omega)).trans (data i j)

theorem Movement.short (h : Movement B c us v) :
    v 127 = (coldCount B c:ℤ) ∧ 0 < atReg v 127 ∧ atReg v 127 ≤ us.length := by
  refine ⟨h.counters.shorter,?_⟩
  rw [atReg_eq h.counters.shorter,h.length]
  exact GridArgs.prefix_bound B c

theorem Movement.read (h : Movement B c us v) :
    MoveStream.read v n (atReg v 224) us.length = us := by
  apply List.ext_getElem (MoveStream.read_length ..)
  intro i _ hi
  rw [MoveStream.read_get _ _ _ _ _ hi]
  exact funext (h.rows ⟨i,hi⟩)

/-- Every prefix is represented literally at the unchanged stride,
including the full length and the empty prefix. -/
theorem Movement.prefix (h : Movement B c us v) {k : ℕ} (le : k ≤ us.length) :
    TableAt v (atReg v 224) (us.take k).get ∧
    MoveStream.read v n (atReg v 224) k = us.take k := by
  refine ⟨?_,by rw [← GridArgs.read_take v n _ le,h.read]⟩
  intro i
  have hi : i.val < us.length := by
    exact i.isLt.trans_le ((List.length_take_le ..).trans le)
  simpa only [List.get_eq_getElem,List.getElem_take] using h.rows ⟨i.val,hi⟩

theorem Movement.samples (h : Movement B c us v) : GridArgs.Samples B c us v := by
  obtain ⟨short,pos,le⟩ := h.short
  have top := atReg_eq h.full
  have coldRead : coldRows n v = us.take (atReg v 127) := (h.prefix le).2
  have hotRead : hotRows n v = us := by
    unfold hotRows
    rw [h.full, Int.toNat_natCast]
    exact h.read
  refine ⟨hotRead,?_,?_,coldRead.symm,top.symm,MoveStream.read_length ..,pos,le.trans_eq top.symm⟩
  · rw [h.counters.upper,Int.toNat_natCast]
    exact List.take_of_length_le h.length.le
  · rw [h.counters.lower,Int.toNat_natCast,coldRead,atReg_eq short]
    rfl

theorem Movement.both (h : Movement B c us v) :
    hotRows n v = us ∧ coldRows n v = ForestInput.prefixOf B (cold c n) 4 us ∧
    TableAt v (atReg v 224) (hotRows n v).get ∧
    TableAt v (atReg v 224) (coldRows n v).get ∧
    atReg v 224 + atReg v 127*n ≤ atReg v 131 := by
  have sm := h.samples
  have le := h.short.2.2
  exact ⟨sm.whole,(sm.both h.counters).2,by rw [sm.whole]; exact h.rows,
    by rw [← sm.take]; exact (h.prefix le).1,
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _).trans h.room⟩

#print axioms movement
#print axioms Movement.prefix
#print axioms Movement.samples
#print axioms Movement.both

end CVPRelease.TrialStock
