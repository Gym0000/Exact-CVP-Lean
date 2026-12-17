import ExactCVP.ReleaseOrientSwitchRoute

/-! # A pure sparse return inside an arbitrary host -/

namespace CVPRelease.OrientSwitch

open LinftySVP.Algorithm (Memory Program State run)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open CVP.Parameters (hot)
open Spec (Coeff)
open FlagImage (Stage)
open OrientFork (Request Raw Paid Width Caps Searched Packet Folded Resident
  front sparse low writes read polynomial)

variable {m n k L : ℕ} {r : Request m n} {body : Slot} {P Z : Program} {T : ℕ → ℕ}
    {s z y : State} {cap : Caps}

/-- Both arms return to the same instruction. On a dense return the
packet records the chronological candidates behind the selected pointer. -/
structure Output (r : Request m n) (body : Slot) (s : State) (x : Coeff n) (y : State) : Prop where
  live : y.halted = false
  pc : y.pc = exitPC body s.pc
  kept : Frame r.F s.mem y.mem
  raw : Raw r y.mem
  resident : Resident r.F x y.mem
  small : r.Small → x = r.choice ∧ Searched r y.mem ∧ SameOutside (writes r) s.mem y.mem
  large : r.cutoff < r.count → ∃ p : Packet n, Folded r p y.mem ∧ x = r.combine p.values

/-- The sparse proof records the exact interval after the jump as well
as the elapsed time and every write of the entire placed path. -/
structure SparseReturn (r : Request m n) (body : Slot) (k L : ℕ)
    (P : Program) (s z y : State) : Prop where
  paid : Paid (r.window k) L P s y r.sparseTicks (writes r)
  next : y.pc = exitPC body s.pc
  result : Searched r y.mem
  arm : Paid (r.window k) L P z y (17 + SparsePairs.searchTicks r.count m n) (writes r)
  trace : Edge.ExactRun (r.window k) sparse z.mem y.mem
    (17 + SparsePairs.searchTicks r.count m n) (writes r)

theorem Routed.search (h : Routed r body k L P s z) (fit : Width r k) (on : 0 < z.mem 210) :
    ∃ y, SparseReturn r body k L P s z y := by
  have small := h.tested.on.mp on
  obtain ⟨pc, _, here⟩ := h.sparse_entry small
  obtain ⟨v, path, out⟩ := OrientFork.sparse_exact h.tested.raw fit small
  have eq : z.pc + (lowered sparse).size = exitPC body s.pc := by
    rw [pc, OrientFork.sparse_size]
    rfl
  obtain ⟨y, paid, next, mem⟩ := OrientFork.pay (post := fun u => u = v) path rfl h.paid.live
    here (eq.le.trans h.limit)
  have pre : Paid (r.window k) L P s z (r.frontTicks+1) (writes r) :=
    ⟨h.paid.span, h.paid.live, writePrefix_mono h.paid.written Finset.subset_union_left⟩
  refine ⟨y, ?_, next.trans eq, mem.symm ▸ out, paid, mem.symm ▸ path⟩
  rw [Request.sparseTicks, ← Nat.add_assoc]
  exact pre.join paid

theorem SparseReturn.pieces (a : SparseReturn r body k L P s z y)
    (h : Routed r body k L P s z) :
    Runs (r.window k) front s.mem r.frontTicks low (fun u => u = z.mem) ∧
    PrefixIn front s.mem r.frontTicks low ∧
    Runs (r.window k) sparse z.mem (17 + SparsePairs.searchTicks r.count m n)
      (writes r) (fun u => Searched r u ∧ SameOutside (writes r) z.mem u) ∧
    PrefixIn sparse z.mem (17 + SparsePairs.searchTicks r.count m n) (writes r) :=
  ⟨h.trace.runs rfl, h.trace.writes, a.trace.runs ⟨a.result, a.trace.frame⟩, a.trace.writes⟩

theorem SparseReturn.charged (a : SparseReturn r body k L P s z y) :
    FlagImage.Local P s y (r.sparseCost k L) := a.paid.charge (r.sparse_charge k L)

/-- The multiplicity in the uniform bound comes from the actual tested
word. No product factor is carried through to the dense arm. -/
theorem SparseReturn.tested_budget (a : SparseReturn r body k L P s z y)
    (h : Routed r body k L P s z) :
    r.u*r.v ≤ (z.mem 211).toNat ∧ (z.mem 211).toNat = 2^(n-hot r.c n) ∧
    r.sparseTicks ≤ r.sparseCost k L ∧
    y.time ≤ s.time + r.sparseCost k L ∧
    r.sparseCost k L ≤ ((z.mem 211).toNat+1)*polynomial m n (r.widths k L) := by
  rw [h.tested.decision.2.1, Int.toNat_natCast]
  exact ⟨a.result.small, rfl, a.paid.ticks (r.sparse_charge k L), a.charged.time,
    (r.sparse_cap a.result.small k L).trans
      (Nat.mul_le_mul_left _ (OrientFork.uniform_poly le_rfl))⟩

theorem SparseReturn.prefix_frame (a : SparseReturn r body k L P s z y)
    {j : ℕ} (le : j ≤ r.sparseTicks) {x : State} (hx : x ∈ (run P j s).support) :
    SameOutside (writes r) s.mem x.mem ∧ Frame r.F s.mem x.mem ∧
    ∀ i ≥ r.stop, x.mem i = s.mem i := by
  have fr := a.paid.written.frame j le x hx
  have lay := a.result.raw.layout
  exact ⟨fr, Frame.of_keep (OrientFork.keep_writes lay fr), OrientFork.after_stop lay fr⟩

/-- The search may overwrite dirty allocation space. Only the tail
starting at the computed new frontier needs to be clean here. -/
theorem SparseReturn.stage (a : SparseReturn r body k L P s z y)
    (clean : Guest.Clean r.stop s.mem) (Z : Program) (T : ℕ → ℕ) :
    Stage P s (r.sparseCost k L) (Orient.law r.c r.B r.t r.w r.xs r.ys Z T)
      (Output r body s) (PMF.pure ⟨r.choice, y, r.sparseTicks⟩) := by
  have small := a.result.small
  have seg := (Flow.at_entry P y r.choice).prepend a.paid.span.run
  rw [PMF.pure_map, Nat.add_zero] at seg
  refine ⟨seg.weaken (a.paid.ticks (r.sparse_charge k L)), ?_, ?_⟩
  · rw [PMF.pure_map]
    exact (Request.sparse_law small Z T).symm
  · intro e he
    obtain rfl := (PMF.mem_support_pure_iff ..).mp he
    obtain ⟨fr, kept, tail⟩ := a.prefix_frame le_rfl
      (x := y) (by rw [a.paid.span.run, PMF.mem_support_pure_iff])
    exact ⟨⟨a.paid.live, a.next, kept, a.result.raw,
      a.result.resident (fun i hi => (tail i hi).trans (clean i hi)),
      fun _ => ⟨rfl, a.result, fr⟩, fun gt => (not_lt.mpr small gt).elim⟩, a.charged.time⟩

/-- No hypotheses about the unexecuted slot, well-formedness, widths,
or the old contents of any output cell. -/
theorem sparse_call (a : Raw r s.mem) (small : r.Small) (clean : Guest.Clean r.stop s.mem)
    (live : s.halted = false) (put : At P s.pc (program body s.pc)) :
    let L := exitPC body s.pc
    ∃ z y, Routed r body r.inputBits L P s z ∧ SparseReturn r body r.inputBits L P s z y ∧
      ∀ Z T, Stage P s (r.sparseCost r.inputBits L) (Orient.law r.c r.B r.t r.w r.xs r.ys Z T)
        (Output r body s) (PMF.pure ⟨r.choice, y, r.sparseTicks⟩) := by
  obtain ⟨z, h⟩ := route a r.inputBits live put le_rfl
  obtain ⟨y, ret⟩ := h.search r.fits (h.tested.on.mpr small)
  exact ⟨z, y, h, ret, ret.stage clean⟩

theorem empty_call (a : Raw r s.mem) (empty : r.u = 0 ∨ r.v = 0)
    (clean : Guest.Clean (r.F+n) s.mem) (live : s.halted = false)
    (put : At P s.pc (program body s.pc)) :
    ∃ y, run P (5*(n-hot r.c n)+8*n+63) s = PMF.pure y ∧
      Output r body s 0 y ∧ y.mem 217 = (r.F : ℤ) ∧ y.mem 225 = ((r.F+n : ℕ) : ℤ) ∧
      Edge.RowAt y.mem r.F (0 : Coeff n) ∧ Guest.Clean (r.F+n) y.mem ∧
      y.mem 33 = 0 ∧ y.mem 220 = 0 := by
  obtain ⟨small, ticks, stop, zero⟩ := OrientFork.empty_ticks empty
  have tail : Guest.Clean r.stop s.mem := stop.symm ▸ clean
  obtain ⟨_, y, _, ret, stage⟩ := sparse_call a small tail live put
  have out : Output r body s r.choice y :=
    ((stage [] id).post _ ((PMF.mem_support_pure_iff ..).mpr rfl)).1
  have cnt : r.count = 0 := Nat.mul_eq_zero.mpr empty
  obtain ⟨row, idx, score⟩ := ret.result.result.empty cnt
  have ptr := ret.result.ptrs.answer
  have free := ret.result.ptrs.tail
  have fresh := out.resident.endpoints
  simp only [Request.bases, cnt, Nat.zero_mul, Nat.add_zero] at ptr row
  rw [stop] at free
  rw [free, Int.toNat_natCast] at fresh
  exact ⟨y, ticks ▸ ret.paid.span.run, zero ▸ out, ptr, free, row,
    fresh.2.2.2.2.2.2, idx, score⟩

#print axioms Routed.search
#print axioms SparseReturn.pieces
#print axioms SparseReturn.charged
#print axioms SparseReturn.tested_budget
#print axioms SparseReturn.prefix_frame
#print axioms SparseReturn.stage
#print axioms sparse_call
#print axioms empty_call

end CVPRelease.OrientSwitch
