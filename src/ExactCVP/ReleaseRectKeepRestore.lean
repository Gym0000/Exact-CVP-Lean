import ExactCVP.ReleaseRectKeepRecover

/-!
# Restoring the caller at the actual decoder return

The original memory specifies which signed words are to be restored.
Only the header and spill cells are read to recover the bank.
-/
namespace CVPRelease.RectKeep

open LinftySVP.Algorithm (Memory State Program run bits addressBits WellFormed)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RectSetup (Bank Raw Space Ports Payload rowWidth coeffWidth)
open RecoverRows (Answer)
open CVPRelease.Flow
open CVP.Parameters (Schedule Fits)
open CVP.Parameters renaming block → exponent

variable {p : Bank} {n a b c d q : ℕ} {m u : Memory} {W : Window}
  {C : Twice.Cleared d n} {D : RecoverRows.Arrays n a b q}
  {R : Twice.Tables n a b c} {h : Spec.Coeff n} {H Z : Program} {s t : State}

variable {F : ℕ} {v : Memory} {z : State} {y : Exit (Answer a b c n)}

structure Reload (F : ℕ) (m u v : Memory) : Prop where
  bank : ∀ j, 134 ≤ j → j < 200 → v j = m j
  base : v 126 = (F : ℤ)
  answer : v 214 = ((F+66 : ℕ) : ℤ)
  reported : Reported u v

theorem mem_reload {i F : ℕ} : i ∈ Spill.writes .restore ptr F regs ↔
    i = 20 ∨ 134 ≤ i ∧ i < 200 := by
  simp only [Spill.writes, Finset.mem_insert, mem_regs]
  rfl

theorem leave_checked (hi : 265 ≤ F) (room : F+66 ≤ W.hi)
    (header : u 264 = ((F+66 : ℕ) : ℤ)) (fits : ReportFits W u)
    (saved : Saved F m u) (wide : width m ≤ W.width) :
    ∃ v, Spill.Checked W leaveOps u v leaveWrites ∧ Reload F m u v := by
  obtain ⟨x, prep, ans, base, out⟩ := recover_report hi room header fits
  have cells (i : ℕ) (lt : i < 66) : x (F+i) = m (134+i) := by
    refine (prep.frame _ ?_).trans (saved i lt)
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_rg]
    omega
  have fit : Spill.Fits .restore F regs x W.width := by
    intro i lt
    rw [count] at lt
    change bits (x (F+i)) ≤ W.width
    rw [cells i lt]
    exact width_iff.mp wide _ (by omega) (by omega)
  obtain ⟨v, load, order⟩ := Spill.checked valid (by omega : 258 ≤ F) base
    (by rw [count]; exact room) fit
  have sub : Spill.writes .restore ptr F regs ⊆ leaveWrites := by
    intro i h
    rw [mem_reload] at h
    rw [mem_leave]
    omega
  have keep (j : ℕ) (diff : j ≠ 20) (away : j < 134 ∨ 200 ≤ j) : v j = x j :=
    load.frame j (by rw [mem_reload]; omega)
  rw [leaveOps, ← List.append_assoc]
  refine ⟨v, (prep.enlarge Finset.subset_union_left).append (load.enlarge sub), ?_,
    (keep _ (by decide) (by decide)).trans base, (keep _ (by decide) (by decide)).trans ans,
    ⟨(keep _ (by decide) (by decide)).trans out.flag,
     (keep _ (by decide) (by decide)).trans out.x,
     (keep _ (by decide) (by decide)).trans out.y,
     (keep _ (by decide) (by decide)).trans out.z⟩⟩
  intro j lo high
  have lt : j-134 < regs.length := by rw [count]; omega
  have atSlot : v regs[j-134].val = m (134+(j-134)) :=
    (order (j-134) lt).trans (cells _ (by omega))
  rw [index, Nat.add_sub_of_le lo] at atSlot
  exact atSlot

/-- A path in the same host starting at a particular guest exit. -/
structure Restore (H : Program) (F c : ℕ) (m : Memory) (s z : State) : Prop where
  path : BlockRun (window F c (width m)) leaveOps 207 leaveWrites H s z
  out : Reload F m s.mem z.mem

theorem Restore.runs (e : Restore H F c m s z) :
    Runs (window F c (width m)) leaveText s.mem 207 leaveWrites
      (fun v => v = z.mem ∧ Reload F m s.mem v) ∧
    PrefixIn leaveText s.mem 207 leaveWrites ∧ SameOutside leaveWrites s.mem z.mem :=
  ⟨e.path.exactRun.runs ⟨rfl, e.out⟩, e.path.writes, e.path.frame⟩

theorem Restore.keep (e : Restore H F c m s z) (i : ℕ) (hi : 215 ≤ i) :
    z.mem i = s.mem i :=
  e.path.frame i (by rw [mem_leave]; omega)

theorem Restore.frontier (e : Restore H F c m s z) : z.mem 111 = s.mem 111 :=
  e.path.frame _ (by rw [mem_leave]; decide)

theorem leave_placed (hi : 265 ≤ F) (header : s.mem 264 = ((F+66 : ℕ) : ℤ))
    (fits : ReportFits (window F c (width m)) s.mem) (saved : Saved F m s.mem)
    (live : s.halted = false) (site : Guest.Placed H s.pc leaveCode) :
    ∃ z, Restore H F c m s z := by
  obtain ⟨v, cert, out⟩ := leave_checked hi (le_max_left ..) header fits saved le_rfl
  obtain ⟨z, path, eq⟩ := place cert leave_length live site
  exact ⟨z, path, eq.symm ▸ out⟩

theorem Entry.retained (e : Entry H p C D R h s t)
    (res : RectSetup.Result Z (shifted p) C D R h t y) : Saved p.free s.mem y.state.mem := by
  intro i lt
  have hi := e.input.space.high
  exact (res.old _ (by omega) (by change p.free+i < p.free+66; omega)).trans (e.saved i lt)

/-- No success or clock test is needed for this physical continuation. -/
theorem restore (e : Entry H p C D R h s t)
    (res : RectSetup.Result Z (shifted p) C D R h t y)
    (site : Guest.Placed H (t.pc+(RectSetup.program t.pc Z).length) leaveCode) :
    ∃ z, Restore H p.free c s.mem y.state z :=
  leave_placed e.input.space.high res.header.dst (report_fits e.input.space res _)
    (e.retained res) res.live (by rw [res.pc]; exact site)

#print axioms leave_checked
#print axioms Restore.runs
#print axioms leave_placed
#print axioms Entry.retained
#print axioms restore

end CVPRelease.RectKeep

