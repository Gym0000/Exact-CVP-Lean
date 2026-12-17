import ExactCVP.ReleaseRootPassAccess

/-! Per-clock observations for the placed root pass. -/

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

open Slots (Access TraceIn blockAccess observe block_trace trace_done trace_more)

theorem round_trace (sp : Space w p u B) (r : Ranks a f) (st : Core p a side B i.val b hs m) :
    TraceIn round m (roundAccess p a side i b hs.length) := by
  obtain ⟨v,prep,⟨ptr,args⟩,fv,_⟩ := prepare_exact sp r st.data st.cells st.idx st.rows st.stride
  have st' := st.keep sp (fv.mono prep_sub) (by
    intro q hq
    exact fv q (by simp only [prepRegs, Finset.mem_insert, Finset.mem_singleton]; omega))
  obtain ⟨z,call,⟨state,ptr'⟩,_,_⟩ := call_exact sp r st' ptr args
  have input : Burst.Input (partner p a side i) (row a side i) i (side i)
      b (p.out+3*hs.length) v := ⟨⟨args,st'.quota,st'.ptr⟩,st'.cells.row i⟩
  have burst : TraceIn Burst.burst v
      (Burst.schedule (partner p a side i) (p.out+3*hs.length) (hit a side i b).reads) := by
    rw [hit_size]
    intro P s hm live code
    exact (Burst.burst_trace (layout sp r st.balance side i) input (Burst.fits_of_high sp.count)
      P s hm live code).observed
  rw [← Burst.schedule_length (partner p a side i) (p.out+3*hs.length)] at call
  exact (prepare_trace sp st).seq prep (burst.seq call (finish_trace sp r state ptr'))

theorem loop_trace (sp : Space w p u B) (r : Ranks a f) (balance : k+j = u)
    (st : Ready p a side B k b hs m) :
    TraceIn loop m (remaining p a side b hs.length ((List.finRange u).drop k)) := by
  induction j generalizing k b m hs with
  | zero =>
    have eq : k = u := by omega
    subst k
    rw [List.drop_eq_nil_of_le List.length_finRange.le]
    have done : TraceIn loop m Middle.exitTest := by
      apply trace_done
      change ¬0 < m 33
      simp [st.gate, Burst.gate]
    cases b <;> exact done
  | succ j ih =>
    cases b with
    | zero =>
      rw [remaining]
      apply trace_done
      change ¬0 < m 33
      simp [st.gate, Burst.gate]
    | succ b =>
      have hk : k < u := by omega
      let i : Fin u := ⟨k,hk⟩
      have on : 0 < m (r[33] : Fin 256).val := by
        change 0 < m 33
        rw [st.gate, Burst.gate, ite_eq_right hk.ne]
        omega
      obtain ⟨v,path,next,_,_⟩ := round_exact (i := i) sp r st.toCore
      rw [← round_length p a side i (b+1) hs.length] at path
      have rest := ih (by omega : k+1+j = u) (next.ctrl sp)
      rw [List.length_append, ← (hit_spec a side i (b+1)).1] at rest
      rw [Middle.suffix_cons hk, remaining]
      exact trace_more on (round_trace (i := i) sp r st.toCore) path rest

theorem scan_trace (sp : Space w p u B) (r : Ranks a f)
    (data : Input p a side B m) (blank : Cells p a side 0 m) :
    TraceIn scan m (List.replicate 9 Access.other ++ remaining p a side B 0 (List.finRange u)) := by
  obtain ⟨v,path,core,_,_⟩ := setup_exact sp data blank
  obtain ⟨z,guard,ready,_,_⟩ := test_exact sp (Nat.zero_le _) core
  have rest := loop_trace sp r (Nat.zero_add u) ready
  rw [List.drop_zero] at rest
  have start : TraceIn (block setup) m (List.replicate 6 .other) := block_trace setup rfl m
  have check : TraceIn (block test) v [.other,.other,.other] := block_trace test rfl v
  exact start.seq path (check.seq guard rest)

theorem root_trace (sp : Space w p u B) (r : Ranks a f) (data : Input p a side B m) :
    TraceIn root m (schedule p a side B) := by
  obtain ⟨v,path,⟨saved,blank⟩,_,_⟩ := clear_exact sp data
  rw [← Middle.clear_length] at path
  exact (clear_trace sp data).seq path (scan_trace sp r saved blank)

end CVPRelease.RootPass
