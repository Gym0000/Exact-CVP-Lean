import ExactCVP.ReleaseOrientSwitchCode

/-! # The actual branch state and recovery of the caller's inputs -/

namespace CVPRelease.OrientSwitch

open LinftySVP.Algorithm (Memory Program State WellFormed run)
open LinftySVP.Algorithm.Structured (At fragment SameOutside testState testState_pc)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix writeTarget)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open CVP.Parameters (hot)
open Edge (RowAt TableAt ExactRun)
open OrientFork (Request Raw Tested Paid front low sparse front_size keep_low pay)

variable {m n F k L : ℕ} {r : Request m n} {u v w : Memory}
    {body : Slot} {P : Program} {s z : State}

/-- The five raw bases can still alias. All five are above the guest's
private words, even for zero-length regions. -/
structure High (r : Request m n) : Prop where
  left : 265 ≤ r.x
  right : 265 ≤ r.y
  shift : 265 ≤ r.shift
  matrix : 265 ≤ r.matrix
  target : 265 ≤ r.target

theorem High.free (hi : High r) (a : Raw r u) : 265 ≤ r.F :=
  hi.shift.trans ((Nat.le_add_right ..).trans a.layout.shift.last)

/-- Equality only at the two endpoints. This imposes no condition on
intermediate stores, on 132 through 264 or on unused low words. -/
structure Frame (F : ℕ) (u v : Memory) : Prop where
  regs : ∀ i, 120 ≤ i → i ≤ 131 → v i = u i
  high : ∀ i, 265 ≤ i → i < F → v i = u i

theorem Frame.trans (f : Frame F u v) (g : Frame F v w) : Frame F u w :=
  ⟨fun i l h => (g.regs i l h).trans (f.regs i l h),
   fun i l h => (g.high i l h).trans (f.high i l h)⟩

theorem Frame.of_keep (f : OrientFork.Keep F u v) : Frame F u v :=
  ⟨fun i l h => f.bank i l (by omega), fun i l h => f.high i (by omega) h⟩

theorem Frame.of_low (f : SameOutside low u v) (F : ℕ) : Frame F u v :=
  of_keep (keep_low f F)

theorem Frame.raw (f : Frame r.F u v) (a : Raw r u) (hi : High r) : Raw r v := by
  have row {p d : ℕ} {x : Spec.Coeff d} (lo : 265 ≤ p) (last : p+d ≤ r.F)
      (h : RowAt u p x) : RowAt v p x :=
    fun i => (f.high _ (by omega) (by omega)).trans (h i)
  have table {p d : ℕ} {X : Split.IntTable d n} (lo : 265 ≤ p) (last : p+d*n ≤ r.F)
      (h : TableAt u p X) : TableAt v p X :=
    Edge.tableAt_iff_flat.mpr (row lo last (Edge.tableAt_iff_flat.mp h))
  refine ⟨a.pos, a.layout, ?_, table hi.left a.layout.left.last a.left,
    table hi.right a.layout.right.last a.right, row hi.shift a.layout.shift.last a.shift,
    table hi.matrix a.layout.matrix.last a.matrix, row hi.target a.layout.target.last a.target⟩
  constructor <;> rw [f.regs _ (by decide) (by decide)]
  exacts [a.regs.rows, a.regs.cols, a.regs.q, a.regs.h, a.regs.u, a.regs.v, a.regs.x,
    a.regs.y, a.regs.shift, a.regs.free, a.regs.matrix, a.regs.target]

/-- The same paid path supplies both the physical decision and the
register state passed to the selected continuation. -/
structure Routed (r : Request m n) (body : Slot) (k L : ℕ) (P : Program) (s z : State) : Prop where
  paid : Paid (r.window k) L P s z (r.frontTicks+1) low
  wellFormed : WellFormed z
  tested : Tested r s.mem z.mem
  trace : ExactRun (r.window k) front s.mem z.mem r.frontTicks low
  pc : z.pc = if 0 < z.mem 210 then sparsePC body s.pc else densePC s.pc
  placed : Placed P s.pc body
  limit : exitPC body s.pc ≤ L

theorem route (a : Raw r s.mem) (k : ℕ) (live : s.halted = false)
    (put : At P s.pc (program body s.pc)) (limit : exitPC body s.pc ≤ L) :
    ∃ z, Routed r body k L P s z := by
  have place := placement put
  have le : sparsePC body s.pc ≤ L := (Nat.le_add_right ..).trans limit
  have bound : s.pc + (lowered front).size ≤ L := by
    have := (sites body s.pc).2.2.2.1
    rw [front_size]
    unfold densePC at *
    omega
  have room := a.layout.room k
  obtain ⟨b, path, out⟩ := OrientFork.front_exact a room
  obtain ⟨x, pre, pc, mem⟩ := pay (post := fun u => u = b) path rfl live place.start bound
  rw [front_size] at pc
  have head : P[x.pc]? = some (.jmpPos 210 (sparsePC body s.pc)) := pc.symm ▸ place.jump
  have d : Tested r s.mem x.mem := mem.symm ▸ out
  have step := Steps.testSpan (w := r.window k) pre.live head le
    (lt_trans (show 210 < 256 by decide) room.test.bank) (d.word _)
  have written : WritePrefix P x 1 low := Build.Trace.first head (by simp [writeTarget])
  refine ⟨testState 210 (sparsePC body s.pc) x, pre.join ⟨step, rfl, written⟩,
    show WellFormed (testState 210 (sparsePC body s.pc) x) from le_max_right _ _, d,
    show ExactRun (r.window k) front s.mem x.mem r.frontTicks low from mem.symm ▸ path,
    ?_, place, limit⟩
  simp only [testState_pc, pc]
  rfl

theorem Routed.charged (h : Routed r body k L P s z) :
    FlagImage.Local P s z (r.frontCost k L) := h.paid.charge (r.front_charge k L)

theorem Routed.sparse_entry (h : Routed r body k L P s z) (small : r.Small) :
    z.pc = sparsePC body s.pc ∧ z.mem 210 = 1 ∧
    At P z.pc (fragment ctl (lowered sparse) z.pc) := by
  have pc := h.pc.trans (ite_eq_left (h.tested.on.mpr small))
  obtain ⟨_, _, out⟩ := h.tested.physical
  exact ⟨pc, out.sparse.mpr (r.scaled.mp small), pc.symm ▸ h.placed.search⟩

/-- All facts supplied by the caller to this invocation of the linked
dense code. The original free word in 129 is still the base of a clean suffix. -/
structure DenseEntry (r : Request m n) (body : Slot) (P : Program) (s z : State) : Prop where
  raw : Raw r z.mem
  high : High r
  clean : Guest.Clean r.F z.mem
  kept : Frame r.F s.mem z.mem
  live : z.halted = false
  wf : WellFormed z
  site : z.pc = densePC s.pc
  placed : Guest.Placed P z.pc (body z.pc)
  next : z.pc + (body z.pc).length = foldPC body s.pc
  large : r.cutoff < r.count
  flag : z.mem 210 = 0
  power : z.mem 211 = (r.cutoff : ℤ)
  quota : z.mem 212 = (Meter.limit r.c n : ℤ)
  excess : z.mem 27 = (r.count : ℤ) - r.cutoff

theorem Routed.entry (h : Routed r body k L P s z) (hi : High r)
    (clean : Guest.Clean r.F s.mem) (large : r.cutoff < r.count) :
    DenseEntry r body P s z := by
  have big : ¬r.Small := not_le.mpr large
  have pc := h.pc.trans (ite_eq_right (mt h.tested.on.mp big))
  obtain ⟨_, _, out⟩ := h.tested.physical
  obtain ⟨_, power, quota, excess⟩ := h.tested.decision
  exact ⟨h.tested.raw, hi, OrientFork.clean_low h.paid.frame h.tested.raw.layout.high clean,
    Frame.of_low h.paid.frame _, h.paid.live, h.wellFormed, pc, pc.symm ▸ h.placed.dense,
    by rw [pc]; rfl, large, out.dense.mpr (lt_of_not_ge (mt r.scaled.mpr big)),
    power, quota, excess⟩

/-- Both directions use the actual branch instruction, including the
case of a slot of length zero. -/
theorem Routed.sites_iff (h : Routed r body k L P s z) :
    (z.pc = sparsePC body s.pc ↔ r.count * 2^hot r.c n ≤ 2^n) ∧
    (z.pc = densePC s.pc ↔ 2^n < r.count * 2^hot r.c n) := by
  have ne := (sites body s.pc).2.2.2.1.ne
  rw [← not_le, ← r.scaled, ← h.tested.on, h.pc]
  by_cases on : 0 < z.mem 210
  · simp [on, Ne.symm ne]
  · simp [on, ne]

theorem dense_handoff (a : Raw r s.mem) (hi : High r) (clean : Guest.Clean r.F s.mem)
    (live : s.halted = false) (put : Guest.Placed P s.pc (program body s.pc))
    (large : r.cutoff < r.count) :
    ∃ z, Routed r body 0 (exitPC body s.pc) P s z ∧ DenseEntry r body P s z := by
  obtain ⟨z, h⟩ := route a 0 live put le_rfl
  exact ⟨z, h, h.entry hi clean large⟩

#print axioms High.free
#print axioms Frame.trans
#print axioms Frame.of_keep
#print axioms Frame.of_low
#print axioms Frame.raw
#print axioms route
#print axioms Routed.charged
#print axioms Routed.wellFormed
#print axioms Routed.sparse_entry
#print axioms Routed.entry
#print axioms Routed.sites_iff
#print axioms dense_handoff

end CVPRelease.OrientSwitch
