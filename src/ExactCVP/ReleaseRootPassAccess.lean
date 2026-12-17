import ExactCVP.ReleaseRootPassSchedule

/-! The indirect addresses computed by each block, including dirty-memory initialization. -/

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

theorem zero_trace (sp : Space w p u B) (hj : j ≤ 2*u)
    (ptr : m 221 = (p.tmp : ℤ)) (h : Pilot.B.SortRegs m j 0) :
    TraceIn (.whilePos r[22] (block Pilot.B.sortZeroOps)) m (Middle.clearing p j) := by
  have high := sp.tmpHigh
  induction j generalizing m with
  | zero =>
    apply trace_done
    change ¬0 < m 22
    rw [h.1]
    simp
  | succ j ih =>
    have on : 0 < m (r[22] : Fin 256).val := by change 0 < m 22; rw [h.1]; omega
    obtain ⟨v,path,⟨cnt,_⟩,fr,_⟩ := clear_one sp hj ptr h
    have ctrl : ctl ∈ insert (p.tmp+j) Middle.regs := Finset.mem_insert_of_mem Middle.ctrl_mem
    have f := fr.update ctrl 1
    have ptr' := (f 221 (by simp only [Finset.mem_insert, Middle.mem_regs]; omega)).trans ptr
    have cnt' : Pilot.B.SortRegs (v.update ctl 1) j 0 := by
      simpa [Pilot.B.SortRegs, show ctl = 256 from rfl] using cnt
    have addr : ((p.tmp : ℤ)+j).toNat = p.tmp+j := by omega
    have shape : blockAccess Pilot.B.sortZeroOps m =
        [.other,.other,.write (p.tmp+j)] := by
      simp [Pilot.B.sortZeroOps, blockAccess, observe, Named.Op.lower, Op.instruction,
        Op.eval, Finsupp.update_apply, h.1, h.2.1, ptr, addr]
    have obs := block_trace Pilot.B.sortZeroOps rfl m
    rw [shape] at obs
    exact trace_more on obs path (ih (by omega) ptr' cnt')

theorem clear_trace (sp : Space w p u B) (data : Input p a side B m) :
    TraceIn Middle.clearLanes m (Middle.clearAccess p u) := by
  obtain ⟨v,path,cnt,fr,_⟩ := begin_exact sp data.rows
  have ptr := (fr 221 (by rw [Middle.mem_regs]; omega)).trans data.tmp
  have start : TraceIn (block Middle.startClear) m [.other,.other,.other] :=
    block_trace Middle.startClear rfl m
  exact start.seq path (zero_trace sp le_rfl ptr cnt)

theorem prepare_trace (sp : Space w p u B) (st : Core p a side B i.val b hs m) :
    TraceIn prepare m (prepAccess p a side i) := by
  obtain ⟨v,path,⟨key,flag⟩,fr,_⟩ := fetch_exact sp st.data st.idx
  have rows := (fr _ (by simp)).trans st.rows
  have tmp := (fr _ (by simp)).trans st.data.tmp
  obtain ⟨z,loc,⟨_,other⟩,_,_⟩ := locate_exact sp tmp rows key flag
  have ah : ((p.home : ℤ)+i.val).toNat = p.home+i.val := by omega
  have af : ((p.flags : ℤ)+i.val).toNat = p.flags+i.val := by omega
  have first : blockAccess fetch m =
      [.other,.read (p.home+i.val),.other,.read (p.flags+i.val)] := by
    simp [fetch, blockAccess, observe, Named.Op.lower, Op.instruction, Op.eval,
      Finsupp.update_apply, st.data.home, st.data.flags, st.idx, ah, af]
  have last : blockAccess probe z =
      [.read (slot p (a.addr i) (!(side i))),.other] := by
    simp [probe, blockAccess, observe, Named.Op.lower, Op.instruction, other]
  have start := block_trace fetch rfl m
  have stop := block_trace probe rfl z
  rw [first] at start
  rw [last] at stop
  have middle : TraceIn (block locate) v (List.replicate 5 .other) := block_trace locate rfl v
  exact start.seq path (middle.seq loc stop)

theorem record_trace (sp : Space w p u B) (r : Ranks a f)
    (st : Core p a side B i.val b hs m) (ptr : m 26 = (own p a side i : ℤ)) :
    TraceIn record m (recordAccess p a side i) := by
  obtain ⟨v,path,⟨_,addr⟩,fr,_⟩ := target_exact sp r st.cells ptr st.stride
  have ptr' := (fr _ (by simp)).trans ptr
  have high := sp.tmpHigh
  have := (dest_bounds r p side i).1
  have ne : 26 ≠ dest p a side i := by omega
  have first : blockAccess target m = [.read (own p a side i),.other,.other] := by
    simp [target, blockAccess, observe, Named.Op.lower, Op.instruction, ptr]
  have last : blockAccess push v = [.write (dest p a side i),.other,.write (own p a side i)] := by
    simp [push, blockAccess, observe, Named.Op.lower, Op.instruction, Op.eval,
      Finsupp.update_apply, addr, ptr', ne]
  have start := block_trace target rfl m
  have stop := block_trace push rfl v
  rw [first] at start
  rw [last] at stop
  exact start.seq path stop

theorem finish_trace (sp : Space w p u B) (r : Ranks a f)
    (st : Core p a side B i.val b hs m) (ptr : m 26 = (own p a side i : ℤ)) :
    TraceIn (.seq record advance) m
      (recordAccess p a side i ++ [.other,.other,.other,.other]) := by
  obtain ⟨v,path,_,fr,_⟩ := record_exact sp r st.cells st.idx st.unit ptr st.stride
  have keep := touch_keep sp.tmpHigh r fr
  have idx := (keep _ (by decide) (by decide)).trans st.idx
  have unit := (keep _ (by decide) (by decide)).trans st.unit
  obtain ⟨z,step,_⟩ := move_exact (i := i) sp idx unit
  have moved : TraceIn (block move) v [.other] := block_trace move rfl v
  have guard : TraceIn (block test) z [.other,.other,.other] := block_trace test rfl z
  exact (record_trace sp r st ptr).seq path (moved.seq step guard)

end CVPRelease.RootPass
