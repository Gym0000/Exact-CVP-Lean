import ExactCVP.ReleaseMoveLimits

/-! # Exact 28-word save list and its charge on an actual counted input -/
namespace CVPRelease.MoveLimits
open LinftySVP.Algorithm (State Memory Program bits)
open Spec (Basis cvpBits)
open CVP.Parameters (Cost Schedule HasRate hot)
open FlagLayout (Bases)
open Greedy (Tapes replay)
open Setup (size_self bits_nat)
open GramRebase (stageWidth stage_rate)
open InputBounds (W W_rate)
open CountGate (output)
open BasisGrid (fieldBase rowBase gridBase)
open CanonGate (start)
open MoveBank (tracked)
open MoveControl (preserve)

variable {m n L w : ℕ} {A : Basis m n} {x : Tapes n} {t : Fin m → ℚ}
    {s z : State} {c : Schedule} {a : Bases}

/-- Region occupied by the original flag, the materialized grid and the two scales. -/
theorem locations (_r : CanonGate.Ready c A t x a s) :
    let o := output A x a
    let g := Grid.entryBits (replay A x n).basis
    let f := start A x a
    a.free ≤ rowBase a m n ∧ rowBase a m n + m*n ≤ f ∧
    fieldBase a m n ≤ f ∧ gridBase a m n ≤ f ∧ GridRAM.count m n g ≤ f ∧ f ≤ o := by
  intro o g f
  have offset := BasisGrid.rowBase_eq a m n
  have high := BasisGrid.gridBase_eq a m n
  have l : gridBase a m n ≤ f := Nat.le_add_right ..
  have k : GridRAM.count m n g ≤ f := (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
    (Nat.le_add_left ..)
  have old : f ≤ o := by
    change f ≤ CanonRows.nextFree f m n
    rw [CanonRows.next_eq]; exact Nat.le_add_right ..
  exact ⟨by omega,(BasisGrid.rows_end ..).trans (BasisGrid.after_le ..),by omega,l,k,old⟩

theorem scoreBound (c : Schedule) {m L : ℕ} (hm : m ≤ L) (n : ℕ) :
    DenomRAM.workBits (m*n+m) (stageWidth L) ≤ width c n L := by
  have le : (m*n+m)*stageWidth L ≤ (L*n+L)*stageWidth L := by gcongr
  unfold DenomRAM.workBits width
  exact max_le (Nat.le_add_left ..) (le.trans ((Nat.le_add_left ..).trans (Nat.le_succ _)))

theorem headBound (c : Schedule) (n L a : ℕ) (h : a ≤ CanonGate.room n L) :
    n + a + stageWidth L + L + c.q.size + c.h.size + 1 ≤ width c n L := by
  unfold width addr; omega

set_option maxHeartbeats 600000 in
theorem small (full : LinearIndependent ℚ A.col) (r : CountGate.Ready c A t x a s z)
    (j : ℕ) (member : tracked j) (ne : j ≠ 105) :
    bits (z.mem j) ≤ width c n (cvpBits A t).length := by
  let L := (cvpBits A t).length
  let b := (replay A x n).basis
  let f := start A x a
  let o := output A x a
  obtain ⟨v,y,bank,out⟩ := r.before.built
  have cap : o ≤ CanonGate.room n L := r.before.next
  have lim : o ≤ width c n L := cap.trans (by unfold width addr;omega)
  have dim := (InputBounds.input full t).rows
  have den := (CacheRAM.wire_den A t).2.trans ((InputBounds.length_le_W _).trans (UpdateRows.width_le L).1)
  have hg : Grid.entryBits b ≤ stageWidth L :=
    BasisGrid.entry_bound (GramRebase.at_stage t x full n) (GramRebase.stage_small t x full n) den
  obtain ⟨startRow,rows,field,grid,gridN,inc⟩ := locations r.before
  have smallNat {i : ℕ} (h : i ≤ o) : bits (i:ℤ) ≤ width c n L := (size_self _).trans (h.trans lim)
  have before (i : ℕ) (h : 219 ≤ i ∧ i ≤ 229 ∨ 239 ≤ i ∧ i ≤ 255 ∨ i = 209) :
      z.mem i = s.mem i := preserve r.keep i (h.imp_right (fun e => e.imp_right Or.inl))
  by_cases hi : 240 ≤ j
  · have hj : j ≤ 255 := by unfold tracked at member;omega
    have hs : SafeStart.a L ≤ SafeStart.free L m n := by
      rw [← SafeStart.free_eq A t L]; exact Nat.le_add_right ..
    have l := r.before.layout
    have ht := l.transformation
    have hc := l.matrix
    have src : SafeStart.free L m n ≤ a.cols := (Nat.le_add_right _ _).trans l.consumed
    have ha : a.free ≤ o := by unfold o; omega
    rw [before j (by omega)]
    exact (header (L:=L) bank.header dim ha (by omega) (by omega) (by omega) den j hi hj).trans
      (headBound c n L o cap)
  have wm : m ≤ L := dim
  have score : CanonRows.score f m n ≤ o := (Nat.le_add_right _ (m*n+m)).trans
    ((CanonRows.zeros_eq f m n).symm.le.trans (Nat.le_add_right _ m))
  have tgt : CanonRows.target f m n ≤ o :=
    (Nat.le_add_right _ m).trans (Nat.le_add_right _ m)
  have zeros : CanonRows.zeros f m n ≤ o := Nat.le_add_right ..
  unfold tracked at member
  rcases member with h | ⟨lo,up⟩ | h | ⟨lo,up⟩ | h | ⟨lo,up⟩
  · contradiction
  · interval_cases j
    · rw [r.saved.grid]; exact smallNat (grid.trans inc)
    · rw [r.saved.length]; exact smallNat (gridN.trans inc)
    · rw [r.saved.width]
      exact (size_self _).trans (hg.trans (show stageWidth L ≤ width c n L by unfold width;omega))
  · subst j; rw [before 209 (by decide),r.before.fields]; exact smallNat (field.trans inc)
  · rw [before j (by omega)]
    interval_cases j
    · exact out.bound.1.trans (scoreBound c wm n)
    · rw [out.pointers.matrix]; exact smallNat score
    · rw [out.pointers.rhs]; exact smallNat tgt
    · rw [out.pointers.zero]; exact smallNat zeros
    · rw [out.pointers.next]; exact smallNat le_rfl
  · subst j
    rw [r.computed.moveOne.height]
    have h := (bounds full t x c).2.1
    exact (size_self _).trans (h.trans (by unfold width addr;omega))
  · have hj : j = 239 := by omega
    subst j
    rw [before 239 (by decide),bank.profile.next]
    exact smallNat inc

#print axioms locations
#print axioms small
end CVPRelease.MoveLimits
