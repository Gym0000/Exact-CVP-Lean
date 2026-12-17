import ExactCVP.ReleaseOrientFork
import ExactCVP.ReleaseGroupEngine
import ExactCVP.ReleaseFlagStage
import ExactCVP.ReleaseOrientSwitchBoundary

/-!
# A program-level caller for the released orientation law

`program body pc` installs the unmodified program `body (pc+29)` between
the tested front and the fold. The code has 303 other instructions.
Neither a proof, the solver law, a size bound, nor any request data is
used to construct a jump. The live dispatch establishes a valid peak
counter without any initial peak bound. `placement` and `embedded` split an arbitrary
host placement. `text_image` proves agreement with the old Text image
when the slot happens to come from that compiler.

The raw words in 120 through 131 have the OrientFork conventions. The
five input regions start at or above 265 and end at or before F. They
may overlap. The starting suffix from F is clean. `dispatch` isolates the
single local obligation after the actual jump. Its ordered replies must
arrive at the fold PC in the same host with a real descriptor in 222
and a clean frontier in 225. Only the original twelve registers and
the interval [265,F) are compared between the two endpoints.

* `release` gives the single charged stage, physical readout law, and
  explicit postconditions for every supported exit. `caller` is the
  shorter form. `Call.resume` allows arbitrary host continuations.
* `sparse_call` and `empty_call` have no slot obligation. The sparse
  path is pure. `Call.sparse_budget` reads the cutoff from 211.
* `Routed.arithmetic`, `Routed.compatible` and `Call.compatible` connect
  the actual successor PCs to the scaled test and the released caller.
  `DenseEntry.orders_ready` and `DenseEntry.meters` specialize the two
  group orders with the actual cleared targets, lists and quota.
* `Call.dense` retains the exact slot distribution and its continuation.
  `Continued.tie` and `Continued.both_missing` describe the corresponding
  pointers. `Call.first_minimum` gives stable sparse occurrence order.
* `Spill.closed` instantiates the stage on forced double timeout, with
  two transiently overwritten caller words and an internal absolute jump.
-/

namespace CVPRelease.OrientSwitch

open LinftySVP.Algorithm (Program State WellFormed run run_add)
open LinftySVP.Algorithm.Structured (At)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open CVP.Parameters (hot)
open Spec (Coeff)
open CVPRelease.Flow (Exit)
open FlagImage (Stage)
open OrientFork (Request Raw Paid Caps Replies read low testOps pay)

variable {m n k L : ℕ} {r : Request m n} {body : Slot} {cap : Caps}
    {P Z : Program} {T : ℕ → ℕ} {s z : State} {μ : PMF (Exit (Coeff n))}

/-- The nested test and dispatch in this very run. In particular its
charged return is followed by the fetch at the original PC plus 28. -/
theorem Routed.orientation (h : Routed r body k L P s z) (a : Raw r s.mem)
    (live : s.halted = false) :
    ∃ x y, Paid (r.window k) L P s x 6 low ∧ x.pc = s.pc+6 ∧
      OrientTest.AtInput r.c n r.u r.v x.mem ∧ At P x.pc (OrientTest.codeAt x.pc) ∧
      OrientTest.Returned r.c n r.u r.v P x y (OrientTest.exactTicks r.c n r.u r.v) ∧
      OrientTest.Footprint P x y (OrientTest.exactTicks r.c n r.u r.v) ∧
      y.pc = s.pc+28 ∧ run P r.frontTicks s = PMF.pure y ∧
      P[y.pc]? = some (.jmpPos 210 (sparsePC body s.pc)) ∧
      run P 1 y = PMF.pure z ∧ z.mem = y.mem := by
  obtain ⟨_, prep, input⟩ := OrientFork.test_exact a (a.layout.room k)
  have le : s.pc + (lowered (block testOps)).size ≤ L := by
    have lim := h.limit
    change s.pc+6 ≤ L
    unfold exitPC sparsePC foldPC densePC at lim
    omega
  obtain ⟨x, pre, px, i⟩ := pay (post := OrientTest.AtInput r.c n r.u r.v)
    prep input live h.placed.start.first le
  have here : At P x.pc (OrientTest.codeAt x.pc) := px.symm ▸ h.placed.start.second
  obtain ⟨y, ret, foot, test⟩ := OrientTest.exact_placed i pre.live here
  change x.pc = s.pc+6 at px
  have py : y.pc = s.pc+28 := by rw [ret.pc, px]
  have head : P[y.pc]? = some (.jmpPos 210 (sparsePC body s.pc)) := by
    rw [py]; exact h.placed.jump
  have frontPath : run P r.frontTicks s = PMF.pure y := by
    rw [Request.frontTicks, run_add, pre.span.run, PMF.pure_bind, test]
  have jump := h.paid.span.run
  rw [run_add, frontPath, PMF.pure_bind] at jump
  have same := (test_run ret.live head).symm.trans jump
  have eq : LinftySVP.Algorithm.Structured.testState 210 (sparsePC body s.pc) y = z :=
    (PMF.mem_support_pure_iff ..).mp (by rw [← same, PMF.mem_support_pure_iff])
  exact ⟨x, y, pre, px, i, here, ret, foot, py, frontPath, head, jump, by rw [← eq]; rfl⟩

/-- Produce the actual handoff before requesting a dense proof. Either
the caller is already certified, or one stage at this exact state
suffices. The slot never has to certify a different initial state. -/
theorem dispatch (a : Raw r s.mem) (hi : High r) (clean : Guest.Clean r.F s.mem)
    (live : s.halted = false)
    (put : Guest.Placed P s.pc (program body s.pc)) (cap : Caps) (Z : Program) (T : ℕ → ℕ) :
    let L := exitPC body s.pc
    ∃ z, Routed r body r.inputBits L P s z ∧
      ((z.pc = sparsePC body s.pc ∧ z.mem 210 = 1 ∧ r.count ≤ 2^(n-hot r.c n) ∧
        ∃ y, Call r body r.inputBits L cap Z T P s z (PMF.pure ⟨r.choice, y, r.sparseTicks⟩)) ∨
       (DenseEntry r body P s z ∧ 0 < z.mem 27 ∧
        ∀ ν, Stage P z cap.cost (r.orders Z T) (RepliesAt r body cap s) ν →
          ∃ μ, Call r body r.inputBits L cap Z T P s z μ)) := by
  intro L
  obtain ⟨z, h⟩ := route a r.inputBits live put le_rfl
  refine ⟨z, h, ?_⟩
  by_cases on : 0 < z.mem 210
  · have small := h.tested.on.mp on
    obtain ⟨pc, bit, _⟩ := h.sparse_entry small
    obtain ⟨μ, c⟩ := conditional (cap := cap) (Z := Z) (T := T) a hi clean h
      (fun _ => r.fits) (fun e => (not_lt.mpr small e.large).elim)
    obtain ⟨y, _, eq⟩ := c.sparse small
    exact .inl ⟨pc, bit, small, y, eq ▸ c⟩
  · have large := lt_of_not_ge (mt h.tested.on.mpr on)
    have entry := h.entry hi clean large
    exact .inr ⟨entry, entry.positive.2.2.1, fun ν stage =>
      conditional a hi clean h (fun _ => r.fits) (fun _ => ⟨ν, stage⟩)⟩

/-- Every supported endpoint has a genuine row at the pointer in 217,
even when both replies are absent. The charge controls both elapsed
instructions and logarithmic RAM time. -/
theorem Call.result (c : Call r body k L cap Z T P s z μ)
    (e : Exit (Coeff n)) (he : e ∈ μ.support) :
    let u := e.state.mem
    let p := (u 217).toNat
    let f := (u 225).toNat
    e.state.pc = exitPC body s.pc ∧ e.state.halted = false ∧ WellFormed e.state ∧
    Raw r u ∧ (∀ i, 120 ≤ i → i ≤ 131 → u i = s.mem i) ∧
    (∀ i, 265 ≤ i → i < r.F → u i = s.mem i) ∧
    u 217 = (p : ℤ) ∧ u 225 = (f : ℤ) ∧ 258 ≤ p ∧ r.F ≤ f ∧ p+n ≤ f ∧
    Edge.RowAt u p e.value ∧ Guest.Clean f u ∧
    e.ticks ≤ charge r k L cap ∧ e.state.time ≤ s.time + charge r k L cap := by
  have stage := c.uniform
  obtain ⟨out, time⟩ := stage.post e he
  obtain ⟨ptr, top, lower, ge, endRow, row, clean⟩ := out.resident.endpoints
  exact ⟨out.pc, out.live, c.wellFormed e he,
    out.raw, out.kept.regs, out.kept.high, ptr, top, lower, ge, endRow, row, clean,
    stage.segment.bounded e he, time⟩

/-- Explicitly guarded version of the release. No width assumption on
the input coefficients or program-length assumption is required. -/
theorem release (a : Raw r s.mem) (hi : High r) (clean : Guest.Clean r.F s.mem)
    (live : s.halted = false)
    (put : Guest.Placed P s.pc (program body s.pc))
    (slot : 2^(n-hot r.c n) < r.u*r.v → ∀ z, run P (r.frontTicks+1) s = PMF.pure z →
      DenseEntry r body P s z → ∃ ν, Stage P z cap.cost (r.orders Z T) (RepliesAt r body cap s) ν) :
    let L := exitPC body s.pc
    let B := charge r r.inputBits L cap
    ∃ z μ, Call r body r.inputBits L cap Z T P s z μ ∧
      Stage P s B (Orient.law r.c r.B r.t r.w r.xs r.ys Z T) (Output r body s) μ ∧
      μ.map (fun e => read n e.state.mem) = Orient.law r.c r.B r.t r.w r.xs r.ys Z T ∧
      ∀ e ∈ μ.support, e.state.pc = L ∧ e.state.halted = false ∧ WellFormed e.state ∧
        Frame r.F s.mem e.state.mem ∧ Raw r e.state.mem ∧
        Edge.RowAt e.state.mem (e.state.mem 217).toNat e.value ∧
        Guest.Clean (e.state.mem 225).toNat e.state.mem ∧
        e.ticks ≤ B ∧ e.state.time ≤ s.time + B := by
  obtain ⟨z, μ, c⟩ := whole a hi clean live put slot
  refine ⟨z, μ, c, c.uniform, c.read_law, fun e he => ?_⟩
  obtain ⟨pc, running, well, raw, bank, high, _, _, _, _, _, row, fresh, ticks, clock⟩ :=
    c.result e he
  exact ⟨pc, running, well, ⟨bank, high⟩, raw, row, fresh, ticks, clock⟩

/-- One returning stage in the host and the exact law of the scalar
row decoded from the supported machine states. -/
theorem caller (a : Raw r s.mem) (hi : High r) (clean : Guest.Clean r.F s.mem)
    (live : s.halted = false)
    (put : Guest.Placed P s.pc (program body s.pc)) (slot : Supplies r body cap Z T P s) :
    ∃ μ, Stage P s (charge r r.inputBits (exitPC body s.pc) cap)
      (Orient.law r.c r.B r.t r.w r.xs r.ys Z T) (Output r body s) μ ∧
      μ.map (fun e => read n e.state.mem) = Orient.law r.c r.B r.t r.w r.xs r.ys Z T := by
  obtain ⟨_, μ, c⟩ := whole a hi clean live put slot
  exact ⟨μ, c.uniform, c.read_law⟩

#print axioms program
#print axioms length
#print axioms placement
#print axioms embedded
#print axioms text_image
#print axioms Frame.raw
#print axioms route
#print axioms Routed.orientation
#print axioms Routed.arithmetic
#print axioms Routed.compatible
#print axioms DenseEntry.orders_ready
#print axioms DenseEntry.meters
#print axioms sparse_call
#print axioms empty_call
#print axioms SparseReturn.pieces
#print axioms return_placed
#print axioms Returned.pieces
#print axioms dense_call
#print axioms Continued.tie
#print axioms Continued.both_missing
#print axioms conditional
#print axioms dispatch
#print axioms Call.compatible
#print axioms Call.first_minimum
#print axioms Call.sparse_budget
#print axioms Call.dense_budget
#print axioms Call.result
#print axioms Call.resume
#print axioms release
#print axioms caller
#print axioms Spill.linked
#print axioms Spill.closed
#print axioms Test.opaqueSlot
#print axioms Test.host
#print axioms Test.placed_tie
#print axioms Test.placed_empty
#print axioms Test.one_over
#print axioms Test.zero_rank
#print axioms Test.placed_spill

end CVPRelease.OrientSwitch
