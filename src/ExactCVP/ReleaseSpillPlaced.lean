import ExactCVP.ReleaseSpillRuns

/-!
# Paid execution at an arbitrary live site

A tight window stops just past the last cell. The library span can charge
for the caller's PC limit. Since every instruction falls through, the
actual charge also satisfies a bound independent of placement.
-/

namespace CVPRelease.Spill

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open LinftySVP.Algorithm.LinkedBounds
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

/-- Exclusive address limit and data width, with no allocation or initialization. -/
def window (p n w : ℕ) : Window := ⟨258, p+n, w, by decide⟩

/-- The usual library polynomial for n transferred words, w data bits and
A address bits. -/
def costBound (n w A : ℕ) : ℕ := (1 + 3*A + Nat.pow (w+A+3) 2) * (3*n)

theorem cost_eq (p n w L : ℕ) :
    (window p n w).unit L * (3*n) = costBound n w (addressBits (max (p+n) L)) := rfl

/-- Sum of actual opcode prices in successive execution memories. -/
noncomputable def bill (d : Direction) (h : Reg) (rs : List Reg) (m : Memory) : ℕ :=
  Clear.blockCharge (ops d h 0 rs) m

def budget (p n w : ℕ) : Adaptive.Charge := ⟨3*n, costBound n w (VerifyBlock.bitCount (p+n))⟩

variable {H : Program} {s t z : State} {d : Direction} {h r : Reg}
  {rs : List Reg} {p n w L j : ℕ} {m u : Memory}

theorem Checked.bill_le
    (c : Checked (window p rs.length w) (ops d h 0 rs) m u (writes d h p rs)) :
    bill d h rs m ≤ costBound rs.length w (addressBits (p+rs.length)) := by
  have pay := WalkAdvance.charge_bound c.safe
  rw [ops_length, cost_eq, Nat.max_zero] at pay
  exact pay

/-- A single return witness connects the library semantics, the PMF run,
the current PC, and the exact charge on the caller's clock. -/
structure Return (H : Program) (d : Direction) (h : Reg) (p : ℕ) (rs : List Reg)
    (w : ℕ) (s t : State) : Prop where
  valid : Valid h rs
  high : 258 ≤ p
  input : s.mem h.val = (p : ℤ)
  fits : Fits d p rs s.mem w
  start : s.halted = false
  site : Guest.Placed H s.pc (image d h rs)
  checked : Checked (window p rs.length w) (ops d h 0 rs) s.mem t.mem (writes d h p rs)
  ordered : Ordered d p rs s.mem t.mem
  next : t.pc = s.pc + 3*rs.length
  path : Clear.Path H s t (3*rs.length) (bill d h rs s.mem) (writes d h p rs)
  span : ∀ L, s.pc + 3*rs.length ≤ L →
    Span (window p rs.length w) L H s t (3*rs.length)

/-- A live placement of the fixed image suffices. No bound on the PC,
entry time, peak or unrelated memory is required. -/
theorem placed (ok : Valid h rs) (high : 258 ≤ p) (ptr : s.mem h.val = (p : ℤ))
    (wide : Fits d p rs s.mem w) (live : s.halted = false)
    (pl : Guest.Placed H s.pc (image d h rs)) :
    ∃ t, Return H d h p rs w s t := by
  let W := window p rs.length w
  obtain ⟨u, c, result⟩ := checked (W := W) ok high ptr le_rfl wide
  have loc : At H s.pc (fragment ctl (lowered (text d h rs)) s.pc) := by
    rw [fixed]
    exact pl
  have ex := c.exactRun
  obtain ⟨t, mem, pc, running, spans⟩ := ex.steps s rfl
  have trace := spans H live loc
  have actual := (trace _ le_rfl).run
  have time := Clear.block_time c.safe live loc actual
  have pre := ex.writes H s rfl live loc
  rw [ops_length] at actual pre trace
  change t.pc = s.pc + (lowered (text d h rs)).size at pc
  rw [text_size] at pc
  refine ⟨t, ok, high, ptr, wide, live, pl, mem.symm ▸ c, mem.symm ▸ result,
    pc, ⟨actual, running live, time, pre⟩, ?_⟩
  intro L limit
  apply trace
  exact (text_size d h rs).symm ▸ limit

theorem save_placed (ok : Valid h rs) (high : 258 ≤ p) (ptr : s.mem h.val = (p : ℤ))
    (live : s.halted = false) (pl : Guest.Placed H s.pc (saveCode rs h)) :
    ∃ t, Return H .save h p rs (width .save p rs s.mem) s t :=
  placed ok high ptr (fits_width _ _ _ _) live pl

theorem restore_placed (ok : Valid h rs) (high : 258 ≤ p) (ptr : s.mem h.val = (p : ℤ))
    (live : s.halted = false) (pl : Guest.Placed H s.pc (restoreCode rs h)) :
    ∃ t, Return H .restore h p rs (width .restore p rs s.mem) s t :=
  placed ok high ptr (fits_width _ _ _ _) live pl

namespace Return

variable (q : Return H d h p rs w s t)
include q

theorem run_eq : run H (3*rs.length) s = PMF.pure t := q.path.run_eq
theorem live : t.halted = false := q.path.live
theorem clock : t.time = s.time + bill d h rs s.mem := q.path.time

theorem paid : t.time ≤ s.time + costBound rs.length w (addressBits (p+rs.length)) :=
  q.clock.le.trans (Nat.add_le_add_left q.checked.bill_le _)

theorem paid_at (limit : s.pc + 3*rs.length ≤ L) :
    t.time ≤ s.time + costBound rs.length w (addressBits (max (p+rs.length) L)) :=
  (q.span L limit).time

theorem move : Adaptive.Move H (writes d h p rs) (budget p rs.length w) s t
    ⟨3*rs.length, bill d h rs s.mem⟩ := by
  rw [budget, VerifyBlock.bitCount_eq]
  exact ⟨q.path, le_rfl, q.checked.bill_le⟩

theorem exactRun : Edge.ExactRun (window p rs.length w) (text d h rs) s.mem t.mem
    (3*rs.length) (writes d h p rs) := by
  have a := q.checked.exactRun
  rw [ops_length] at a
  exact a

theorem library : Runs (window p rs.length w) (text d h rs) s.mem (3*rs.length)
    (writes d h p rs) (fun u => u = t.mem) := q.exactRun.runs rfl

theorem written : PrefixIn (text d h rs) s.mem (3*rs.length) (writes d h p rs) :=
  q.exactRun.writes

theorem prefix_writes : WritePrefix H s (3*rs.length) (writes d h p rs) := q.path.writes

theorem frame : SameOutside (writes d h p rs) s.mem t.mem := q.path.frame

theorem prefix_frame (hj : j ≤ 3*rs.length) (seen : z ∈ (run H j s).support) :
    SameOutside (writes d h p rs) s.mem z.mem := q.prefix_writes.frame j hj z seen

theorem pointer : t.mem h.val = (p : ℤ) :=
  (q.frame _ (q.valid.pointer q.high)).trans q.input

theorem prefix_pointer (hj : j ≤ 3*rs.length) (seen : z ∈ (run H j s).support) :
    z.mem h.val = (p : ℤ) :=
  (q.prefix_frame hj seen _ (q.valid.pointer q.high)).trans q.input

theorem low (lo : j < 258) (tmp : j ≠ (scratch h).val) (other : j ∉ registers rs) :
    t.mem j = s.mem j := by
  apply q.frame
  have := q.high
  cases d with
  | save => rw [mem_save]; omega
  | restore => exact fun hj => (Finset.mem_insert.mp hj).elim tmp other

theorem outside (hi : 258 ≤ j) (away : j < p ∨ p+rs.length ≤ j) :
    t.mem j = s.mem j := by
  apply q.frame
  cases d with
  | save => rw [mem_save]; omega
  | restore =>
    rw [mem_restore]
    rintro (e | ⟨r, _, e⟩) <;> omega

theorem resume (k : ℕ) : run H (3*rs.length+k) s = run H k t := by
  rw [run_add, q.run_eq, PMF.pure_bind]

end Return

theorem Return.saved (q : Return H .save h p rs w s t) (i : ℕ) (hi : i < rs.length) :
    t.mem (p+i) = s.mem rs[i].val := q.ordered i hi

theorem Return.reloaded (q : Return H .restore h p rs w s t) (i : ℕ) (hi : i < rs.length) :
    t.mem rs[i].val = s.mem (p+i) := q.ordered i hi

theorem Return.save_low (q : Return H .save h p rs w s t)
    (lo : j < 258) (tmp : j ≠ (scratch h).val) : t.mem j = s.mem j := by
  have := q.high
  exact q.frame _ (by rw [mem_save]; omega)

theorem Return.restore_high (q : Return H .restore h p rs w s t)
    (hi : 256 ≤ j) : t.mem j = s.mem j := by
  apply q.frame
  rw [mem_restore]
  rintro (e | ⟨r, _, e⟩) <;> omega

/-- Placement between any two instruction lists, including empty lists. -/
theorem embedded (before after : Program) (d : Direction) (h : Reg) (rs : List Reg) :
    Guest.Placed (before ++ image d h rs ++ after) before.length (image d h rs) := by
  intro i hi
  rw [List.getElem?_append_left (by rw [List.length_append]; omega),
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

#print axioms window
#print axioms costBound
#print axioms budget
#print axioms save_placed
#print axioms restore_placed
#print axioms Return.move
#print axioms Return.paid_at
#print axioms Return.prefix_frame
#print axioms Return.save_low
#print axioms Return.restore_high
#print axioms embedded

end CVPRelease.Spill
