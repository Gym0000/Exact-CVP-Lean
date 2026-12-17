import ExactCVP.ReleaseOrientForkCost

/-! # Execution through the conditional jump and the two live entry PCs -/

namespace CVPRelease.OrientFork

open LinftySVP.Algorithm (Memory Program State run bits addressBits)
open LinftySVP.Algorithm.Structured (At fragment SameOutside Op testState testState_pc transfer
  transfer_pc transfer_mem)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix writeTarget)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Parameters (Schedule hot)
open Spec (Basis Coeff)
open Edge (Fits RowAt TableAt ExactRun rowView)

variable {m n : ℕ}

variable {r : Request m n} {k L pc : ℕ} {P : Program} {body : Text} {s y z : State}

/-- In the false arm the deterministic comparison and the compiler's
two-instruction transfer lie between the body and the sparse entry. -/
structure Placed (P : Program) (pc : ℕ) (body : Text) : Prop where
  start : At P pc (fragment ctl (lowered front) pc)
  jump : P[pc+28]? = some (.jmpPos 210 (sparsePC body pc))
  dense : At P (densePC pc) (fragment ctl (lowered body) (densePC pc))
  fold : At P (foldPC body pc) (fragment ctl (lowered finish) (foldPC body pc))
  back : At P (foldPC body pc+126) [.const ctl 1, .jmpPos ctl (exitPC body pc)]
  search : At P (sparsePC body pc) (fragment ctl (lowered sparse) (sparsePC body pc))

theorem placement (put : At P pc (code body pc)) : Placed P pc body := by
  obtain ⟨head, no, back, yes⟩ := LinftySVP.Algorithm.Structured.Returning.if_parts put.second
  have hp : pc+(lowered front).size+(lowered (denseArm body)).size+3 = sparsePC body pc := by
    rw [front_size, dense_size]
    unfold sparsePC foldPC densePC
    omega
  have hb : pc+(lowered front).size+1+(lowered (denseArm body)).size = foldPC body pc+126 := by
    rw [front_size, dense_size]
    unfold foldPC densePC
    omega
  rw [hp] at head yes
  rw [hp, hb] at back
  exact ⟨put.first, head, no.first, no.second, back, yes⟩

/-- The same run certifies the exact sign observed, charge and full raw
memory, independently of the code in the dense slot. -/
structure Routed (r : Request m n) (body : Text) (k L : ℕ) (P : Program) (s z : State) : Prop where
  paid : Paid (r.window k) L P s z (r.frontTicks+1) low
  tested : Tested r s.mem z.mem
  trace : ExactRun (r.window k) front s.mem z.mem r.frontTicks low
  pc : z.pc = if 0 < z.mem 210 then sparsePC body s.pc else densePC s.pc
  placed : Placed P s.pc body
  limit : exitPC body s.pc ≤ L

theorem route (a : Raw r s.mem) (k : ℕ) (live : s.halted = false)
    (put : At P s.pc (code body s.pc)) (limit : exitPC body s.pc ≤ L) :
    ∃ z, Routed r body k L P s z := by
  have place := placement put
  have le : sparsePC body s.pc ≤ L := (Nat.le_add_right ..).trans limit
  have bound : s.pc + (lowered front).size ≤ L := by
    have := separated body s.pc
    rw [front_size]
    unfold densePC at *
    omega
  have room := a.layout.room k
  obtain ⟨b, path, out⟩ := front_exact a room
  obtain ⟨x, pre, pc, mem⟩ := pay (post := fun u => u = b) path rfl live place.start bound
  rw [front_size] at pc
  have head : P[x.pc]? = some (.jmpPos 210 (sparsePC body s.pc)) := pc.symm ▸ place.jump
  have d : Tested r s.mem x.mem := mem.symm ▸ out
  have step := Steps.testSpan (w := r.window k) pre.live head le
    (lt_trans (show 210 < 256 by decide) room.test.bank) (d.word _)
  have prefixJump : WritePrefix P x 1 low := Build.Trace.first head (by simp [writeTarget])
  refine ⟨testState 210 (sparsePC body s.pc) x, pre.join ⟨step, rfl, prefixJump⟩, d,
    show ExactRun (r.window k) front s.mem x.mem r.frontTicks low from mem.symm ▸ path,
    ?_, place, limit⟩
  simp only [testState_pc, pc]
  rfl

theorem Routed.charged (h : Routed r body k L P s z) :
    FlagImage.Local P s z (r.frontCost k L) := h.paid.charge (r.front_charge k L)

theorem Routed.at_prefix (h : Routed r body k L P s z) (a : Raw r s.mem)
    {j : ℕ} (hj : j ≤ r.frontTicks+1) (hy : y ∈ (run P j s).support) :
    SameOutside low s.mem y.mem ∧ Raw r y.mem ∧ Keep r.F s.mem y.mem ∧
      ∀ i > 256, y.mem i = s.mem i := by
  have fr := h.paid.written.frame j hj y hy
  exact ⟨fr, a.keep (keep_low fr _), keep_low fr _, fun _ _ => fr _ (by rw [mem_low]; omega)⟩

theorem Routed.sparse_entry (h : Routed r body k L P s z) (small : r.Small) :
    z.pc = sparsePC body s.pc ∧ z.mem 210 = 1 ∧
    At P z.pc (fragment ctl (lowered sparse) z.pc) := by
  have pc := h.pc.trans (ite_eq_left (h.tested.on.mpr small))
  obtain ⟨_, _, out⟩ := h.tested.physical
  exact ⟨pc, out.sparse.mpr (r.scaled.mp small), pc.symm ▸ h.placed.search⟩

theorem Routed.dense_entry (h : Routed r body k L P s z) (large : ¬ r.Small) :
    z.pc = densePC s.pc ∧ z.pc ≠ sparsePC body s.pc ∧ z.mem 210 = 0 ∧
    r.cutoff < r.count ∧ 2^n < r.count * 2^hot r.c n ∧ 0 < z.mem 27 ∧
    At P z.pc (fragment ctl (lowered body) z.pc) := by
  have pc := h.pc.trans (ite_eq_right (mt h.tested.on.mp large))
  obtain ⟨_, _, out⟩ := h.tested.physical
  have gt := lt_of_not_ge (mt r.scaled.mpr large)
  have zero := out.dense.mpr gt
  exact ⟨pc, pc ▸ (separated body s.pc).ne, zero, lt_of_not_ge large, gt,
    out.physical.2.2.2.mp zero, pc.symm ▸ h.placed.dense⟩

/-- Isolated handoff even if the dense body has no contract yet. -/
theorem dense_handoff (a : Raw r s.mem) (large : r.cutoff < r.count) (live : s.halted = false)
    (put : At P s.pc (code body s.pc)) :
    ∃ z, Routed r body 0 (exitPC body s.pc) P s z ∧ Raw r z.mem ∧
      z.halted = false ∧ z.pc = densePC s.pc ∧ z.pc ≠ sparsePC body s.pc ∧
      At P z.pc (fragment ctl (lowered body) z.pc) ∧ z.mem 210 = 0 ∧
      z.mem 211 = (r.cutoff : ℤ) ∧ z.mem 212 = (Meter.limit r.c n : ℤ) ∧ 0 < z.mem 27 ∧
      (∀ i, 120 ≤ i → i < 200 → z.mem i = s.mem i) ∧ (∀ i > 256, z.mem i = s.mem i) ∧
      (Guest.Clean r.F s.mem → Guest.Clean r.F z.mem) ∧
      FlagImage.Local P s z (r.frontCost 0 (exitPC body s.pc)) := by
  obtain ⟨z, h⟩ := route a 0 live put le_rfl
  obtain ⟨pc, ne, zero, _, _, pos, code⟩ := h.dense_entry (not_le.mpr large)
  have f := h.paid.frame
  exact ⟨z, h, h.tested.raw, h.paid.live, pc, ne, code, zero, h.tested.decision.2.1,
    h.tested.decision.2.2.1, pos, (keep_low f r.F).bank,
    fun _ _ => f _ (by rw [mem_low]; omega), clean_low f a.layout.high, h.charged⟩

/-- The exact same intermediate state belongs to the full sparse run.
The second interval includes the real search at its own relocated PC. -/
theorem Routed.continue_sparse (h : Routed r body k L P s z) (fit : Width r k)
    (on : 0 < z.mem 210) :
    ∃ y, Paid (r.window k) L P z y (17 + SparsePairs.searchTicks r.count m n) (writes r) ∧
      y.pc = exitPC body s.pc ∧ Searched r y.mem ∧ run P r.sparseTicks s = PMF.pure y := by
  have small := h.tested.on.mp on
  obtain ⟨pc, _, here⟩ := h.sparse_entry small
  obtain ⟨_, path, out⟩ := sparse_exact h.tested.raw fit small
  have eq : z.pc + (lowered sparse).size = exitPC body s.pc := by rw [pc, sparse_size]; rfl
  obtain ⟨y, paid, next, res⟩ := pay (post := Searched r) path out h.paid.live here
    (eq.le.trans h.limit)
  refine ⟨y, paid, next.trans eq, res, ?_⟩
  rw [Request.sparseTicks, ← Nat.add_assoc, LinftySVP.Algorithm.run_add,
    h.paid.span.run, PMF.pure_bind, paid.span.run]

#print axioms placement
#print axioms route
#print axioms dense_handoff
#print axioms Routed.continue_sparse

end CVPRelease.OrientFork

