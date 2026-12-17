import ExactCVP.ReleaseAuxRateText

/-! # Exact write prefix of the shared conversion -/

namespace CVPRelease.AuxRate

open LinftySVP.Algorithm (State Program)
open GramRebase (cache)
open AuxChart (zero rank)
open LayerTables (plan)
open ForestArgs (emitArgs)
open scoped RSA.Machine.Primitives

variable {a : Frame} {w : Layer a} {v u : State} {P : Program}

/-- Reconstruct the cache input after setting register 102. The proof
uses only the packed prefix and the four descriptor words. -/
theorem Entry.packed (e : Entry w v)
    (r : ScheduleRAM.Return P (Transfers.ops zero) 0 2 (Transfers.touched zero) v u)
    (stamp : u.mem 102 = 0) :
    ∃ src, AuxRows.Input (cache a.z a.X a.y) a.hk 0 src a.f u.mem := by
  let p := plan (emitArgs a.n a.l a.i w.F) w.p w.G a.xs.length a.m a.k w.ctx
  obtain ⟨_,out⟩ := e.finished
  have stable (j : ℕ) (lo : 103 ≤ j) : u.mem j = v.mem j :=
    r.frame _ (by simp [Transfers.touched,Transfers.writes,Transfers.dest,zero];omega)
  have high := p.front
  have room : p.F + a.k*AuxChart.rank a.l + a.k ≤ p.next := by
    rw [ChartPack.Plan.next_eq]
    change _ ≤ p.F+a.k*AuxChart.rank a.l+4*a.k
    omega
  have kept := out.chart.toCopied
  obtain ⟨_,old,older,_⟩ := out.source
  rw [← e.addr]
  refine ⟨p.F,⟨high,room,?_,?_⟩,stamp,(stable _ (by decide)).trans out.chart.next,
    (stable _ (by decide)).trans ((older _ (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans old.result.ports.rank),(stable _ (by decide)).trans out.chart.base,
    (stable _ (by decide)).trans ((older _ (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans old.result.ports.cut)⟩
  · exact fun j => (stable _ (by omega)).trans (kept.lines j)
  · exact fun j => (stable _ (by omega)).trans (kept.targets j)

theorem chart_path (e : Entry w v) (site : Guest.Placed P a.pc (AuxChart.program a.pc)) :
    ∃ z j, Path chartText P v z (chartWrites a) j a.chart ∧
      z.pc = a.pc+223 ∧ Converted a v z := by
  have good : Transfers.valid zero := by simp [Transfers.valid,Transfers.dest,Transfers.src,zero]
  have small : Transfers.bounded zero 0 v.mem := by
    simp [Transfers.bounded,zero,Transfers.read,Transfers.src]
  rw [← e.pc,AuxChart.program] at site
  obtain ⟨u,r,mv,copy⟩ := Transfers.execute good small e.live (Compile.placed_left site)
  obtain ⟨src,input⟩ := e.packed r (copy (r[102],r[20]) (by decide))
  have pc : u.pc = v.pc+2 := r.next
  have more := Compile.placed_right site
  rw [show (Transfers.program zero v.pc).length = 2 from (Transfers.length ..).trans rfl,← pc] at more
  obtain ⟨z,j,run,table,law,whereAt,live,count,paid,_⟩ :=
    AuxRows.shared_placed e.rep e.full input mv.live more
  let cost := AuxRows.polynomial (rank a.l) a.k 1 a.cacheBits a.f.size u.pc.size
  have row : Path AuxRows.text P u z (AuxRows.writes 0 a.l a.k 1 a.f) j cost := by
    have hi : j ≤ cost := by
      unfold cost AuxRows.polynomial
      exact count.trans (Nat.le_mul_of_pos_left _ (by omega))
    exact ⟨⟨_,run.paid.steps,run.paid.frame,run.paid.written⟩,law,hi,paid.time,live⟩
  have both := (movement r).join row
  unfold cost at both
  rw [pc,e.pc] at both whereAt
  have fixed (j : ℕ) (lo : 103 ≤ j) : u.mem j = v.mem j :=
    r.frame _ (by simp [Transfers.touched,Transfers.writes,Transfers.dest,zero];omega)
  obtain ⟨_,out⟩ := e.finished
  have clean : Guest.Clean a.f v.mem := e.addr ▸ out.clean
  have clean' : Guest.Clean a.f u.mem :=
    fun j hj => (fixed _ (by have := e.desc.sources.high;omega)).trans (clean j hj)
  have fr := run.result.frame
  exact ⟨z,_,both,whereAt,table,
    fun j lo lt => (fr.old _ lo lt).trans (fixed _ (by omega)),
    fun j lo hi ne => (fr.regs _ (by omega) (by omega) (by omega) ne).trans (fixed _ (by omega)),
    run.result.clean clean'⟩

#print axioms chartText
#print axioms chart_path
end CVPRelease.AuxRate
