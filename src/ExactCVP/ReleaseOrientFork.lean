import ExactCVP.ReleaseOrientTest
import ExactCVP.ReleaseSparsePairs
import ExactCVP.ReleaseScoreFold
import ExactCVP.ReleaseOrientProgram
import ExactCVP.ReleaseFlagStage
import ExactCVP.ReleaseOrientForkCalls
import ExactCVP.ReleaseOrientForkTimeoutRuns
import ExactCVP.ReleaseOrientForkDenseTest
import ExactCVP.ReleaseOrientForkOptional

/-!
# A paid orientation fork with one dense code parameter

`program body` is a returning LinftySVP Text. Its compiled image
`code body pc` has 303 instructions plus the size of the supplied body.
The inputs, layout and any bounds are absent from the program parameters.

| Raw cells | Contents |
| --- | --- |
| 120, 121 | ambient dimension m and rank n |
| 122, 123 | positive schedule denominator q and schedule h |
| 124, 125 | counts u and v of the original lists |
| 126, 127 | row-major X and Y coefficient bases |
| 128, 129 | bit-lift vector base and first free word F |
| 130, 131 | canonical cleared matrix and target bases |

Read-only regions begin at or above 258, may overlap and end at or
before F. The caller preserves 120 through 199 and the high words below F.
Both branches return live at `exitPC body pc`. Cell 217 points to n
coefficient words. Cell 225 points to the first word of the clean suffix.

* `route`, `Routed.orientation` and `dense_handoff` expose the actual
  decision before the two distinct continuations. The body starts at
  pc+29 with the original raw inputs and the test words 210 through 212.
* `sparse_runs`, `sparse_placed`, `Routed.search` and `sparse_call` require
  no dense correctness hypothesis. The allocated regions are sums at F,
  keys at F+uvn and the answer at F+uvn+uv. They can all be dirty.
  `dirty_stage` gives the law and the tail frame even when unrelated
  nonzero words lie beyond the returned endpoint.
* `DenseRun` is the only stochastic interface. Its law is the ordered
  pair of optional replies. The slot returns the descriptor base in 222
  and a clean suffix in 225. The caller sets up and runs the physical
  pair fold, including the backup row on double absence and the return jump.
* `conditional` accepts a local certificate just at the actual handoff.
  `whole`, `release` and `caller` compose the full stage. The charge uses
  the actual product only on the tested sparse side. `Call.resume` gives
  continuation semantics for every sufficient observation budget.
* `Call.protected` covers every compatible prefix through the stochastic
  return, then every supported prefix of the deterministic continuation.
* `Timeout.closed` and `Timeout.program_runs` instantiate the dense contract when both meters must
  reject. `Test` checks the nonzero placement, equality, empty sides, zero
  rank, strict excess, stale words and all optional comparison outcomes.
-/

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

open CVPRelease.Flow (Exit Segment)
open FlagImage (Stage)
variable {r : Request m n} {k L pc : ℕ} {body : Text} {P Z : Program} {T : ℕ → ℕ}
  {s z y : State}

variable {cap : Caps} {ν : PMF (Exit (Replies n))} {μ : PMF (Exit (Coeff n))}

/-- The sparse computation and clock need no initial zero-tail premise.
The last conjunct transports cleanliness exactly when available. -/
theorem dirty_stage (a : Raw r s.mem) (fit : Width r k) (small : r.Small)
    (live : s.halted = false) (put : At P s.pc (code body s.pc))
    (limit : exitPC body s.pc ≤ L) :
    ∃ y, SparseReturn r body k L P s y ∧
      ∀ Z T, Stage P s (r.sparseCost k L) (Orient.law r.c r.B r.t r.w r.xs r.ys Z T)
        (fun v b => b.pc = exitPC body s.pc ∧ b.halted = false ∧ read n b.mem = v ∧
          Searched r b.mem ∧ SameOutside (writes r) s.mem b.mem ∧
          (∀ i ≥ r.stop, b.mem i = s.mem i) ∧
          (Guest.Clean r.stop s.mem → Resident r.F v b.mem))
        (PMF.pure ⟨r.choice, y, r.sparseTicks⟩) := by
  obtain ⟨y, ret⟩ := sparse_placed a fit small live put limit
  have seg := (Flow.at_entry P y r.choice).prepend ret.paid.span.run
  rw [PMF.pure_map, Nat.add_zero] at seg
  have tail := after_stop a.layout ret.paid.frame
  refine ⟨y, ret, fun Z T => ⟨seg.weaken (ret.paid.ticks (r.sparse_charge k L)), ?_, ?_⟩⟩
  · rw [PMF.pure_map]
    exact (Request.sparse_law small Z T).symm
  · intro e he
    obtain rfl := (PMF.mem_support_pure_iff ..).mp he
    exact ⟨⟨ret.pc, ret.paid.live, ret.result.read_eq, ret.result, ret.paid.frame, tail,
      fun clean => ret.result.resident (fun i hi => (tail i hi).trans (clean i hi))⟩,
      ret.charged.time⟩

/-- Split a supported path at the dense return, or at the final state
on sparse input. Neither interval extends into the caller's suffix. -/
theorem Call.protected (c : Call r body k L cap Z T P s μ) (a : Raw r s.mem)
    {e : Exit (Coeff n)} (he : e ∈ μ.support) :
    ∃ j l x, e.ticks = j+l ∧ x ∈ (run P j s).support ∧ run P l x = PMF.pure e.state ∧
      (∀ i ≤ j, ∀ u ∈ (run P i s).support, x ∈ (run P (j-i) u).support →
        Keep r.F s.mem u.mem ∧ Raw r u.mem) ∧
      (∀ i ≤ l, ∀ u ∈ (run P i x).support, SameOutside low x.mem u.mem ∧
        Keep r.F s.mem u.mem ∧ Raw r u.mem) := by
  obtain ⟨j, l, x, eq, reach, path, first, last⟩ := (c.intervals _ he).all_prefixes
  refine ⟨j, l, x, eq, reach, path, ?_, ?_⟩
  · intro i hi u hu hx
    have keep := first _ hi _ hu hx
    exact ⟨keep, a.keep keep⟩
  · intro i hi u hu
    obtain ⟨fr, keep⟩ := last _ hi _ hu
    exact ⟨fr, keep, a.keep keep⟩

theorem Call.sparse_observation (c : Call r body k L cap Z T P s μ)
    (h : Routed r body k L P s z) (on : 0 < z.mem 210) :
    r.count ≤ 2^(n-hot r.c n) ∧
    Runs (r.window k) (program body) s.mem r.sparseTicks (writes r)
      (fun v => Searched r v ∧ SameOutside (writes r) s.mem v) ∧
    PrefixIn (program body) s.mem r.sparseTicks (writes r) ∧
    ∀ e ∈ μ.support, e.ticks = r.sparseTicks ∧
      run P r.sparseTicks s = PMF.pure e.state ∧ WritePrefix P s r.sparseTicks (writes r) ∧
      e.state.time ≤ s.time + (r.u*r.v+1)*polynomial m n (r.widths k L) ∧
      e.state.time ≤ s.time + (2^(n-hot r.c n)+1)*polynomial m n (r.widths k L) := by
  have small := h.tested.on.mp on
  obtain ⟨e, he⟩ := μ.support_nonempty
  have ret := (c.exactSparse small e he).2
  refine ⟨small, ret.path.runs ⟨ret.result, ret.path.frame⟩, ret.pre, ?_⟩
  intro u hu
  obtain ⟨ticks, back⟩ := c.exactSparse small u hu
  exact ⟨ticks, back.paid.span.run, back.paid.written, (back.uniform le_rfl).2⟩

/-- Direct two-case statement with the exact chronological marginal.
The sparse caller needs only the suffix beyond its output to be clean.
The dense obligation is guarded by strict excess over the unscaled cutoff.
The program limit is derived from the actual placement. -/
theorem release (a : Raw r s.mem) (live : s.halted = false)
    (put : At P s.pc (code body s.pc))
    (onSparse : r.u*r.v ≤ 2^(n-hot r.c n) → Width r k ∧ Guest.Clean r.stop s.mem)
    (onDense : 2^(n-hot r.c n) < r.u*r.v →
      Guest.Clean r.F s.mem ∧ Supplies r body cap Z T P s.pc) :
    let L := exitPC body s.pc
    ∃ z μ, Routed r body k L P s z ∧ Call r body k L cap Z T P s μ ∧
      Stage P s (r.cost k L cap) (Orient.law r.c r.B r.t r.w r.xs r.ys Z T)
        (Output r body s) μ ∧
      μ.map (fun e => read n e.state.mem) = Orient.law r.c r.B r.t r.w r.xs r.ys Z T ∧
      (∀ e ∈ μ.support, History P r.F s e.state e.ticks ∧
        e.state.pc = L ∧ e.state.halted = false ∧
        Raw r e.state.mem ∧ Keep r.F s.mem e.state.mem ∧
        Resident r.F e.value e.state.mem ∧ e.state.time ≤ s.time + r.cost k L cap) ∧
      ((z.mem 210 = 1 ∧ z.pc = sparsePC body s.pc ∧ r.u*r.v ≤ (z.mem 211).toNat ∧
        ∀ e ∈ μ.support, e.ticks = r.sparseTicks ∧
          e.state.time ≤ s.time + (r.u*r.v+1)*polynomial m n (r.widths k L) ∧
          e.state.time ≤ s.time + (2^(n-hot r.c n)+1)*polynomial m n (r.widths k L)) ∨
       (z.mem 210 = 0 ∧ DenseEntry r body P s.pc z ∧ z.pc ≠ sparsePC body s.pc ∧
        r.law Z T = (r.orders Z T).map r.combine)) := by
  intro L
  have need : Needs r body k cap Z T P s := by
    unfold Needs
    split
    · exact onSparse ‹r.Small›
    · exact onDense (lt_of_not_ge ‹¬r.Small›)
  obtain ⟨z, μ, h, c⟩ := whole (L := L) a live put le_rfl need
  refine ⟨z, μ, h, c, c.stage, c.read_law, ?_, ?_⟩
  · intro e he
    obtain ⟨out, time⟩ := c.stage.post e he
    exact ⟨c.frames _ he, out.pc, out.live, out.raw, out.kept, out.resident, time⟩
  · by_cases on : 0 < z.mem 210
    · have small := h.tested.on.mp on
      obtain ⟨pc, flag, _⟩ := h.sparse_entry small
      refine .inl ⟨flag, pc, ?_, ?_⟩
      · rw [h.tested.decision.2.1, Int.toNat_natCast]; exact small
      · intro e he
        obtain ⟨_, pow, ticks, time, budget⟩ := h.tested_budget on c he
        rw [pow] at budget
        exact ⟨ticks, time, budget⟩
    · have large := mt h.tested.on.mpr on
      obtain ⟨_, ne, zero, _⟩ := h.dense_entry large
      exact .inr ⟨zero, h.entry large, ne, Request.dense_law large Z T⟩

/-- Convenience entry for a caller whose first free word starts a clean
tail. Source widths and the code endpoint are inferred, including when
either list is empty. The only code parameter is body. -/
theorem caller (a : Raw r s.mem) (clean : Guest.Clean r.F s.mem) (live : s.halted = false)
    (put : At P s.pc (code body s.pc))
    (slot : r.cutoff < r.count → Supplies r body cap Z T P s.pc) :
    ∃ μ, Call r body r.inputBits (exitPC body s.pc) cap Z T P s μ ∧
      μ.map (fun e => read n e.state.mem) = Orient.law r.c r.B r.t r.w r.xs r.ys Z T := by
  have tail : Guest.Clean r.stop s.mem :=
    fun i hi => clean _ (by unfold Request.stop at hi; omega)
  obtain ⟨_, μ, _, call, _, law, _⟩ := release a live put (fun _ => ⟨r.fits, tail⟩)
    (fun gt => ⟨clean, slot gt⟩)
  exact ⟨μ, call, law⟩

#print axioms testOps
#print axioms scoreOps
#print axioms listOps
#print axioms allocOps
#print axioms reserveOps
#print axioms front
#print axioms prepare
#print axioms sparse
#print axioms finish
#print axioms denseArm
#print axioms program
#print axioms code
#print axioms Timeout.slot
#print axioms embedded
#print axioms front_runs
#print axioms route
#print axioms Routed.orientation
#print axioms dense_handoff
#print axioms prepare_exact
#print axioms sparse_runs
#print axioms empty_placed
#print axioms sparse_placed
#print axioms dirty_stage
#print axioms Routed.search
#print axioms SparseReturn.uniform
#print axioms Routed.tested_budget
#print axioms Searched.cases
#print axioms finish_runs
#print axioms return_placed
#print axioms DenseRun.next
#print axioms sparse_call
#print axioms dense_call
#print axioms conditional
#print axioms whole
#print axioms Call.read_law
#print axioms Call.at_prefix
#print axioms Call.protected
#print axioms Call.prefix_frame
#print axioms Call.sparse_observation
#print axioms Call.resume
#print axioms release
#print axioms caller
#print axioms Timeout.closed
#print axioms Timeout.program_runs
#print axioms Test.placed_tie
#print axioms Test.placed_empty
#print axioms Test.rank_zero
#print axioms Test.one_over
#print axioms Test.stale_tie
#print axioms Test.placed_timeout
#print axioms Test.Optional.outcomes

end CVPRelease.OrientFork

