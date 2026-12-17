import ExactCVP.ReleaseScheduleRAMPrologue

/-! # Decode the physical pointer, then hand off to FullTile -/
namespace CVPRelease.ScheduleRAM

open CVP.BlockSearch
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open FullTile (Locations)
open Split (BlockId schedule)

variable {a b c d T B i : ℕ} {m u : Memory} {l : Locations} {H : Program} {s t : State}

theorem header_checked (h : Positive a b c T) (r : Active a b c T i m)
    (bound : indexWidth a b c ≤ B) :
    ∃ u, Checked B headerOps m u headerWrites ∧ Visit i (unrank i (h.inRange r.lt)) u := by
  have w := countWidths h bound
  have wi := (counter_width h r.cur.le bound).1
  obtain ⟨wr,wx,wy,wz⟩ := digit_widths h r.lt bound
  have safe : safeBlock (window B) headerOps m := by
    simp [headerOps,safeBlock,safeOp,Named.Op.lower,Op.instruction,Op.eval,operands,
      memoryAddresses,Finsupp.update_apply,r.cur.next,r.cur.constants.inner,
      r.cur.constants.counts.z,← Int.natCast_ediv,-Int.natCast_mod,← Int.natCast_emod,
      wi,wr,wx,wy,wz,w.inner,w.z,zero_width]
    simp [window]
  have writes : writesIn headerWrites headerOps m := by
    simp [headerOps,writesIn,Named.Op.lower,Op.writeAddress,mem_headerWrites]
  have path : Checked B headerOps m (evalBlock headerOps m) headerWrites :=
    ⟨safe,writes,rfl⟩
  have active := r.keep (u := evalBlock headerOps m)
    (fun j lo hi => path.frame j (by rw [mem_headerWrites]; omega))
  refine ⟨_,path,active,?_,active.split h⟩
  constructor <;> simp [headerOps,evalBlock,Named.Op.lower,Op.eval,Finsupp.update_apply,
    r.cur.next,r.cur.constants.inner,r.cur.constants.counts.z,unrank,
    Int.natCast_ediv,Int.natCast_emod]

theorem header_runs (h : Positive a b c T) (r : Active a b c T i m) :
    Runs (window (indexWidth a b c)) header m 8 headerWrites
      (Visit i (unrank i (h.inRange r.lt))) := by
  obtain ⟨_,path,out⟩ := header_checked h r le_rfl
  exact path.runs rfl out

/-- Only the live control bank is required to compute both copies of the ID. -/
theorem header_placed (h : Positive a b c T) (r : Active a b c T i s.mem)
    (live : s.halted = false) (here : Guest.Placed H s.pc (code header s.pc)) :
    ∃ t, Return H headerOps (indexWidth a b c) 8 headerWrites s t ∧
      Visit i (unrank i (h.inRange r.lt)) t.mem := by
  obtain ⟨_,path,out⟩ := header_checked h r le_rfl
  obtain ⟨t,mv,mem⟩ := path.placed rfl header_size (by decide) rfl live here
  exact ⟨t,mv,mem.symm ▸ out⟩

theorem Inputs.after_header (x : Inputs l a b c d T m) (fr : SameOutside headerWrites m u) :
    Inputs l a b c d T u :=
  x.keep (fun j hj => fr j (by rw [mem_headerWrites]; omega))

theorem Saved.after_header (x : Saved l a b c d T m) (fr : SameOutside headerWrites m u) :
    Saved l a b c d T u :=
  x.keep (fun j lo hi => fr j (by rw [mem_headerWrites]; omega))

/-- Use the caller words as they actually stand in memory. The schedule
entry is indexed by the incoming value of 151 and its proof of validity
comes from the positive counter in 150. -/
theorem header_handoff (h : Positive a b c T) (r : Active a b c T i s.mem)
    (x : Inputs l a b c d T s.mem) (live : s.halted = false)
    (here : Guest.Placed H s.pc (code header s.pc)) :
    ∃ t, ∃ g : BlockId a b c T, Return H headerOps (indexWidth a b c) 8 headerWrites s t ∧
      Visit i g t.mem ∧ (schedule a b c T)[(s.mem 151).toNat]? = some g ∧
      FullTile.Descriptors l d g t.mem ∧
      0 < t.mem 150 ∧ t.mem 150 + t.mem 151 = (count a b c T : ℤ) ∧
      g.1.val*T < a ∧ g.2.1.val*T < b ∧ g.2.2.val*T < c := by
  obtain ⟨t,mv,out⟩ := header_placed h r live here
  refine ⟨t,_,mv,out,?_,out.descriptors (x.after_header mv.frame),
    out.active.pos,out.active.cur.balance,nonempty h _⟩
  rw [r.cur.next,Int.toNat_natCast]
  exact out.index

/-- Placement of the next image is transported without executing any of it. -/
theorem at_fullTile (h : Positive a b c T) (r : Active a b c T i s.mem)
    (x : Inputs l a b c d T s.mem) (live : s.halted = false)
    (here : Guest.Placed H s.pc (code header s.pc ++ FullTile.code (s.pc+8))) :
    ∃ t, ∃ g : BlockId a b c T, Return H headerOps (indexWidth a b c) 8 headerWrites s t ∧
      Visit i g t.mem ∧ FullTile.Descriptors l d g t.mem ∧
      Guest.Placed H t.pc (FullTile.code t.pc) ∧ t.halted = false ∧ WellFormed t := by
  obtain ⟨t,g,mv,out,_,desc,_⟩ := header_handoff h r x live (Compile.placed_left here)
  have pl := Compile.placed_right here
  rw [code_length,header_size] at pl
  exact ⟨t,g,mv,out,desc,by rw [mv.next]; exact pl,mv.live,(mv.well_peak (by decide)).1⟩

#print axioms header_checked
#print axioms header_runs
#print axioms header_placed
#print axioms header_handoff
#print axioms at_fullTile

end CVPRelease.ScheduleRAM
