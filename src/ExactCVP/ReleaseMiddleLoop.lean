import ExactCVP.ReleaseMiddleVisit

/-!
# Chronological loop

The remaining list is a suffix of finRange. The accumulated output and
the two lanes are arbitrary at a loop boundary as long as they match the
machine representation and the output fits the processed prefix.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Middle

open Chronology
open Slots (Exact)

variable {w : Window} {u n k j : ℕ} {p : Bases} {m v : Memory}
    {a : Layout u} {side : Fin u → Bool} {s : Bank u} {hs : List (Hit u)}
    {i x y : Fin u} {b : Bool}

theorem round_exact (sp : Space w p u) (hj : j < u)
    (st : StateAt p a side i.val (j+1) s hs m) :
    let t := midStep a side s i
    Exact w round m (visitCost a side s i + 2) (writes p u (hs ++ t.2).length)
      (StateAt p a side (i.val+1) j t.1 (hs ++ t.2)) := by
  intro t
  have high := sp.tmpHigh
  have low := sp.outHigh
  have small : t.2.length ≤ 1 := (First.burst _ _ _).1
  have bound : (hs ++ t.2).length ≤ i.val+1 := by
    rw [List.length_append]
    exact Nat.add_le_add st.bound small
  refine (visit_exact sp st).seq (j := 2) touch_sub ?_
  intro v fr stored
  have pos := st.pos.keep fr (by
    intro q hq
    simp only [touch, Finset.mem_union, mem_work, mem_rg]
    omega)
  have next := Slots.next_exact sp.room (i.isLt.trans_le sp.count) (hj.trans_le sp.count) pos
  refine next.mono (motion_sub.trans regs_sub) ?_
  intro z fz moved
  have all := (fr.mono touch_sub).trans (fz.mono (motion_sub.trans regs_sub))
  exact ⟨st.data.frame sp (all.mono (writes_mono (bound.trans i.isLt))), moved,
    stored.keep sp (fz.mono motion_sub) (fz _ (by simp [Radix.motion, show ctl = 256 from rfl])),
    bound⟩

def loopCost (a : Layout u) (side : Fin u → Bool) (s : Bank u) (is : List (Fin u)) : ℕ :=
  20*is.length + 10*freshCount a side s is + 21*(midScan a side s is).out.length + 3

theorem loopCost_cons (a : Layout u) (side : Fin u → Bool) (s : Bank u)
    (i : Fin u) (is : List (Fin u)) :
    loopCost a side s (i :: is) =
      1+(visitCost a side s i+2)+2+loopCost a side (midStep a side s i).1 is := by
  simp only [loopCost, freshCount, midScan, Report.step, visitCost, fresh,
    List.length_append, List.length_cons]
  omega

theorem suffix_cons (hk : k < u) :
    (List.finRange u).drop k = (⟨k,hk⟩ : Fin u) :: (List.finRange u).drop (k+1) := by
  rw [List.drop_eq_getElem_cons (by simpa using hk : k < (List.finRange u).length)]
  simp

/-- The output frame extends only up to the final actual count. -/
theorem loop_exact (sp : Space w p u) (balance : k+j = u)
    (st : StateAt p a side k j s hs m) :
    let is := (List.finRange u).drop k
    let final := hs ++ (midScan a side s is).out
    Exact w (.whilePos r[21] round) m (loopCost a side s is) (writes p u final.length)
      (fun z => StateAt p a side u 0 (finish a side s is) final z ∧ z ctl = 1) := by
  dsimp only
  induction j generalizing m k s hs with
  | zero =>
    have eq : k = u := by omega
    subst k
    have nil : (List.finRange u).drop u = [] := List.drop_eq_nil_of_le List.length_finRange.le
    simp only [nil, midScan, Report.zero, finish, List.append_nil]
    exact stop_exact sp.room (regs_sub ctrl_mem) st.pos.rem ⟨st.ctrl sp, by simp⟩
  | succ j ih =>
    have hk : k < u := by omega
    let i : Fin u := ⟨k,hk⟩
    let t := midStep a side s i
    let is := (List.finRange u).drop (k+1)
    let rest := (midScan a side t.1 is).out
    have on : 0 < m (r[21] : Fin 256).val := by
      change 0 < m 21
      rw [st.pos.rem]
      omega
    have wide : bits (m (r[21] : Fin 256).val) ≤ (w.env 0).width := by
      change bits (m 21) ≤ _
      rw [st.pos.rem]
      exact address_word ((show j+1 ≤ u by omega).trans sp.count)
    have le : (hs ++ t.2).length ≤ ((hs ++ t.2) ++ rest).length := by
      rw [List.length_append (as := hs ++ t.2)]
      omega
    have path := (round_exact (i := i) sp (by omega : j < u) st).mono
      (writes_mono le) (fun _ _ h => h)
    rw [suffix_cons hk, loopCost_cons, midScan, finish]
    simp only [Report.step, ← List.append_assoc]
    refine more_exact sp.room (regs_sub ctrl_mem) on wide path ?_
    intro v hv
    exact ih (by omega : k+1+j = u) (hv.ctrl sp)

end CVPRelease.Middle
