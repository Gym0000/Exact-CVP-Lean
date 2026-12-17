import ExactCVP.ReleaseHotPair

/-! # One pair of hot requests as read from the shared concrete setup -/
namespace CVPRelease.HotPair
open LinftySVP.Algorithm (State Memory Program)
open ListHeaders (Side Call Scalars Retained inherited)
open HotSetup (finish shift)
open Spec (Basis Coeff)
open TapeRAM (Tape)
open CanonRows (nextFree)
open FlagImage (Stage)
open SpineLaw (Rows)

variable {m n p f b F : ℕ} {B : Basis m n} {t : Fin m → ℚ} {w : Tape n}
    {x z u : State} {c : Call} {us : Rows n} {side : Side} {P : Program}

structure Setup (B : Basis m n) (t : Fin m → ℚ) (w : Tape n)
    (p f b : ℕ) (us : Rows n) (c : Call) (x z : State) : Prop where
  ready : HotSetup.Ready true x p f b B t w z
  rows : HotSetup.Rows p f m us x.mem
  fields : Scalars {c with F := finish f m n} z.mem
  positive : 0 < n
  full : LinearIndependent ℚ B.col
  split : 15*c.split ≤ n
  count : us.length = c.K

def atFree (c : Call) (F : ℕ) : Call := {c with F := F}

theorem layout (h : Setup B t w p f b us c x z) (side : Side) (le : finish f m n ≤ F) :
    ListInvoke.Layout (side.args p f m n (atFree c F)) (side.view f B t w) B := by
  have hp := ListHeaders.rows_base h.rows
  have high := h.ready.again.high
  obtain ⟨lo,sep,endp⟩ := side.bounds f m n
  have old := ListHeaders.wire_end h.ready hp
  rw [CVPRelease.Input.fields,List.length_append] at old
  have moves := h.rows.room
  rw [h.count] at moves
  have bound : 265 ≤ nextFree p m n := by rw [CanonRows.next_eq];omega
  have last := endp.trans le
  have align : (n+1)*m = m*n+m := by ring
  refine ⟨by exact le_trans (by decide) high,?_,?_,?_,?_,le_trans (by decide) bound,?_,?_,?_,?_,?_,last⟩
  all_goals
    simp only [Side.args,atFree,Side.view,ListHeaders.shifted,WarmClear.scoreBase,
      WarmClear.gramBase,WarmClear.afterSide,WarmClear.scaleAt] at sep ⊢
    omega

noncomputable def law (side : Side) (B : Basis m n) (t : Fin m → ℚ)
    (w : Tape n) (c : Call) (us : Rows n) :=
  GridArgs.listCall B (side.query B t w) ((c.x:ℚ)/c.y) ((c.b:ℚ)/c.q) RecPlan.fair
    c.split c.a (ForestInput.count n 4) us

theorem enter (h : Setup B t w p f b us c x z)
    (old : Retained (finish f m n) z.mem u.mem)
    (keep : ∀ i ∈ inherited side, u.mem i = z.mem i)
    (cursor : u.mem 212 = (F:ℤ)) (clean : Guest.Clean F u.mem) (live : u.halted = false) :
    let a := side.args p f m n (atFree c F)
    let d := side.view f B t w
    let target := side.query B t w
    ListInvoke.Start side.variant a d B t target u ∧
    (ListInvoke.request a d B target u.mem).us = us ∧
    ListSpine.issued (ListInvoke.request a d B target u.mem) = law side B t w c us := by
  intro a d target
  obtain ⟨desc,call⟩ := ListHeaders.recover (c:=atFree c F) h.fields keep cursor clean
  have hp := ListHeaders.rows_base h.rows
  obtain ⟨pre,data⟩ := ListHeaders.warm_input h.ready hp old desc call
  have front := old.frontier h.ready hp clean
  have valid : ListHeaders.Valid side.variant a :=
    ⟨call.positive.1,call.positive.2.1,call.positive.2.2,by cases side <;> simp [Side.variant]⟩
  have saved := ListHeaders.retained_rows h.ready h.rows old desc
    (keep 105 (by simp [inherited]))
  have selected : (ListInvoke.request a d B target u.mem).us = us :=
    RunArgs.read_eq h.count saved.data
  refine ⟨⟨pre,data,valid,layout h side front,h.full,h.positive,h.split,clean,live⟩,selected,?_⟩
  rw [ListSpine.issued,ListSpine.variance_eq,selected];rfl

theorem left_keep {q : ℕ} {tag : Coeff n}
    (h : HotFrames.LeftStart m F q tag z.mem u.mem) :
    ∀ i ∈ inherited .left, u.mem i = z.mem i := by
  intro i hi
  rw [ListHeaders.left_inherited] at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  exact h.unchanged _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem right_keep {G q : ℕ} {tag : Coeff n} {xs : Rows n}
    (h : HotFrames.RightStart m F G q tag z.mem xs u.mem) :
    ∀ i ∈ inherited .right, u.mem i = z.mem i := by
  intro i hi
  have sub : ∀ j ∈ inherited .right, j ∈ HotFrames.left.bank ∧ j ≠ 158 := by
    intro j hj
    rw [ListHeaders.right_inherited] at hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    change j ∈ [158,232,234,239,240,241,221,222,224,105,120,123,126,152,153,154,155] ∧ _
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  exact h.bank i (sub _ hi).1 (sub _ hi).2

#print axioms atFree
#print axioms layout
#print axioms enter
#print axioms left_keep
#print axioms right_keep
end CVPRelease.HotPair
