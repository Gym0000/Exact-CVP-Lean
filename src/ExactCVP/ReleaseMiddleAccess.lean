import ExactCVP.ReleaseMiddleSchedule

/-! Actual address observations for the straight-line blocks and clearing
loop. These are facts about the instructions fetched in the caller. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Middle

open Chronology
open Slots (Exact)

open Slots (Access TraceIn blockAccess observe block_trace trace_done trace_more)

variable {w : Window} {u n k j : ℕ} {p : Bases} {m v : Memory}
    {a : Layout u} {side : Fin u → Bool} {s : Bank u} {hs : List (Hit u)}
    {i x y : Fin u} {b : Bool}

theorem zero_trace (sp : Space w p u) (hj : j ≤ 2*u)
    (ptr : m 221 = (p.tmp : ℤ)) (h : Pilot.B.SortRegs m j 0) :
    TraceIn (.whilePos r[22] (block Pilot.B.sortZeroOps)) m (clearing p j) := by
  have high := sp.tmpHigh
  induction j generalizing m with
  | zero =>
    apply trace_done
    change ¬0 < m 22
    rw [h.1]
    simp
  | succ j ih =>
    have on : 0 < m (r[22] : Fin 256).val := by change 0 < m 22; rw [h.1]; omega
    obtain ⟨v,path,⟨cnt,_⟩,fr,_⟩ := zero_step_exact sp hj ptr h
    have ctrl : ctl ∈ insert (p.tmp+j) regs := Finset.mem_insert_of_mem ctrl_mem
    have f := fr.update ctrl 1
    have ptr' := (f 221 (by simp only [Finset.mem_insert, mem_regs]; omega)).trans ptr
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

theorem clear_trace (sp : Space w p u) (data : Input p a side m) :
    TraceIn clearLanes m (clearAccess p u) := by
  obtain ⟨v,path,regs,fr,_⟩ := startClear_exact sp data.rows
  have now := data.frame sp (fr.mono regs_sub)
  have start : TraceIn (block startClear) m [.other,.other,.other] :=
    block_trace startClear rfl m
  exact start.seq path (zero_trace sp le_rfl now.tmp regs)

theorem fetch_trace (data : Input p a side m) (idx : m 20 = (i.val : ℤ)) :
    TraceIn (block fetch) m
      [.other,.read (p.home+i.val),.other,.read (p.flags+i.val)] := by
  have ah : ((p.home : ℤ)+i.val).toNat = p.home+i.val := by omega
  have af : ((p.flags : ℤ)+i.val).toNat = p.flags+i.val := by omega
  have shape : blockAccess fetch m =
      [.other,.read (p.home+i.val),.other,.read (p.flags+i.val)] := by
    simp [fetch, blockAccess, observe, Named.Op.lower, Op.instruction, Op.eval,
      Finsupp.update_apply, data.home, data.flags, idx, ah, af]
  rw [← shape]
  exact block_trace fetch rfl m

theorem inspect_trace (sp : Space w p u) (data : Input p a side m) (idx : m 20 = (i.val : ℤ)) :
    TraceIn inspect m (inspectAccess p a side i) := by
  obtain ⟨v,path,⟨key,flag⟩,fr,_⟩ := fetch_exact sp data idx
  have rows := (fr _ (by simp)).trans data.rows
  have tmp := (fr _ (by simp)).trans data.tmp
  obtain ⟨z,loc,⟨own,_⟩,_,_⟩ := locate_exact sp tmp rows key flag
  have locateObs : TraceIn (block locate) v [.other,.other,.other,.other,.other] :=
    block_trace locate rfl v
  have shape : blockAccess probe z =
      [.read (slot p (a.addr i) (side i)),.other,.other] := by
    simp [probe, blockAccess, observe, Named.Op.lower, Op.instruction, own]
  have obs := block_trace probe rfl z
  rw [shape] at obs
  exact (fetch_trace data idx).seq path (locateObs.seq loc obs)

theorem claim_trace (sp : Space w p u) (own : m 26 = (slot p x b : ℤ))
    (other : m 27 = (slot p x (!b) : ℤ)) :
    TraceIn (block claim) m (claimAccess p x b) := by
  have high := sp.tmpHigh
  have bound := (mem_rg.mp (slot_mem p x b)).1
  have ne : 27 ≠ slot p x b := by omega
  have shape : blockAccess claim m = claimAccess p x b := by
    simp [claim, claimAccess, blockAccess, observe, Named.Op.lower, Op.instruction, Op.eval,
      Finsupp.update_apply, own, other, ne]
  rw [← shape]
  exact block_trace claim rfl m

theorem triple_trace {q : ℕ} (high : 257 < q) (ptr : m 24 = (q : ℤ)) (unit : m 23 = 1) :
    TraceIn (block storeHit) m (tripleAccess q) := by
  have a1 : ((q : ℤ)+1).toNat = q+1 := by omega
  have a2 : ((q : ℤ)+1+1).toNat = q+2 := by omega
  have ne (l : ℕ) (hl : l ≤ 256) : l ≠ q := by omega
  have ne' (l : ℕ) (hl : l ≤ 256) : l ≠ q+1 := by omega
  have shape : blockAccess storeHit m = tripleAccess q := by
    simp [storeHit, tripleAccess, blockAccess, observe, Named.Op.lower, Op.instruction,
      Op.eval, Finsupp.update_apply, ptr, unit, ne, ne', a1, a2]
  rw [← shape]
  exact block_trace storeHit rfl m

theorem emit_trace (sp : Space w p u) (hn : n < u) (ptr : m 209 = (p.out : ℤ))
    (unit : m 23 = 1) (idx : m 20 = (i.val : ℤ)) (count : m 22 = (n : ℤ))
    (flag : m 25 = (b.toNat : ℤ)) (partner : m 29 = ((y.val+1 : ℕ) : ℤ)) :
    TraceIn emit m (emitAccess p n) := by
  obtain ⟨v,path,_,fr,_⟩ := orderPair_exact sp.room sp.count unit idx flag partner
  have unit' := (fr _ (by simp)).trans unit
  have ptr' := (fr _ (by simp)).trans ptr
  have num := (fr _ (by simp)).trans count
  obtain ⟨z,prep,⟨addr,_⟩,fz,_⟩ := reserve_exact sp hn ptr' unit' num
  have high := sp.outHigh
  have a : TraceIn (block orderPair) m (List.replicate 8 .other) := block_trace orderPair rfl _
  have b' : TraceIn (block reserve) v (List.replicate 5 .other) := block_trace reserve rfl _
  exact a.seq path (b'.seq prep (triple_trace (by omega) addr ((fz _ (by simp)).trans unit')))

end CVPRelease.Middle
