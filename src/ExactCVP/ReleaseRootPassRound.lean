import ExactCVP.ReleaseRootPassCall

/-! One whole trigger, including the return from the embedded Burst text. -/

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

theorem finish_exact (sp : Space w p u B) (r : Ranks a f)
    (st : Core p a side B i.val b hs m) (ptr : m 26 = (own p a side i : ℤ)) :
    Exact w (.seq record advance) m 10 (writes p u hs.length)
      (Ready p a side B (i.val+1) b hs) := by
  refine (record_exact sp r st.cells st.idx st.unit ptr st.stride).seq (j := 1+3)
    ((touch_sub r).trans Finset.subset_union_left) ?_
  intro v fr cells
  have keep := touch_keep sp.tmpHigh r fr
  have idx := (keep _ (by decide) (by decide)).trans st.idx
  have unit := (keep _ (by decide) (by decide)).trans st.unit
  have sub : ({202} : Finset ℕ) ⊆ regs := by simp [mem_regs]
  refine (move_exact (i := i) sp idx unit).seq (j := 3) (sub.trans regs_sub) ?_
  intro z fz moved
  have both := (fr.mono (touch_sub r)).trans (fz.mono (sub.trans Finset.subset_union_left))
  have bal := st.balance
  have saved := st.data.keep sp (both.mono Finset.subset_union_left)
  have reg (q : ℕ) (lo : 30 ≤ q) (hi : q ≤ 205) (ne : q ≠ 202) : z q = m q :=
    (fz _ (by simpa using ne)).trans (keep _ (by omega) (by omega))
  have state : Core p a side B (i.val+1) b hs z :=
    ⟨saved,(reg _ (by decide) (by decide) (by decide)).trans st.rows,
      (reg _ (by decide) (by decide) (by decide)).trans st.stride, (fz _ (by simp)).trans unit,
      moved,(reg _ (by decide) (by decide) (by decide)).trans st.quota,
      (reg _ (by decide) (by decide) (by decide)).trans st.ptr,bal,
      cells.low sp.tmpHigh (fz.mono sub),sp.preserve (by omega : hs.length ≤ B)
        both (Burst.encode_length _) st.out⟩
  exact (test_exact sp i.isLt state).mono (by
    exact Finset.Subset.trans (by simp [mem_regs] : ({33} : Finset ℕ) ⊆ regs) regs_sub)
    (fun _ _ h => h)

/-- 11 instructions of setup, the real burst and 10 instructions of
append, counter motion and guard evaluation. -/
theorem round_exact (sp : Space w p u B) (r : Ranks a f)
    (st : Core p a side B i.val b hs m) :
    let h := hit a side i b
    Exact w round m (29+20*h.reads) (writes p u (hs ++ h.out).length)
      (Ready p a side B (i.val+1) (b-h.reads) (hs ++ h.out)) := by
  intro h
  rw [show 29+20*h.reads = 11+(Burst.ticks h.reads+10) by unfold Burst.ticks; omega]
  refine (prepare_exact sp r st.data st.cells st.idx st.rows st.stride).seq
    (prep_sub.trans regs_sub) ?_
  rintro v fv ⟨ownPtr,args⟩
  have st' := st.keep sp (fv.mono prep_sub) (by
    intro q hq
    exact fv q (by simp only [prepRegs, Finset.mem_insert, Finset.mem_singleton]; omega))
  refine (call_exact sp r st' ownPtr args).seq (Finset.Subset.refl _) ?_
  rintro z _ ⟨state,ptr⟩
  exact finish_exact sp r state ptr

end CVPRelease.RootPass
