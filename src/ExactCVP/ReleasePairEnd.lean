import ExactCVP.ReleaseOrientRelease
import ExactCVP.ReleaseTransfers
import ExactCVP.ReleaseHotSetup
import ExactCVP.ReleaseFlagStage
import ExactCVP.ReleasePairEndRate
import ExactCVP.ReleasePairEndExamples

/-!
# Paid handoff from the second warm list to a chosen coefficient

The executable is `CVPRelease.PairEnd.program pc c Z`. Its length is
`7070 + 32*Z.length`. The two schedule literals are the only specialization
of the adapter. The sizes of the lists and the physical addresses come
from the ten ports of the current trial.

* `from_ports` lists all ten equalities and the five read-only regions.
  `Entry.of_words` accepts flat payloads. Empty intervals may start at F.
* `transfer` puts the original request in 120 through 131. The dense order
  code uses 257 as a physical link. Five instructions save the caller's
  arbitrary signed word at F and advance 129 to F+1. The entire linked
  search starts at pc+18. Five more instructions recover the link and
  restore 129 from the returned bank. No frame during the call is assumed.
* `execute` applies `OrientLink.search` directly. `release` retains its
  underlying dispatch as well. A single time function and constant work
  for every placement, shape, shift, pair of lists and initial memory.
* `Detailed.sparse` gives the pure run and the first minimizing index.
  `Detailed.dense` gives the joint order exits, the physical packet and
  its exact continuation. `Selection.both` resolves the original score.
* `Return.signed` bounds all physical row addresses. `Execution.receipt`
  gives the exact clock sum. `fee_eq` separates the 23 additional steps
  from the search price, and `rate` lifts any rate-zero width budget.
-/
namespace CVPRelease.PairEnd

open LinftySVP.Algorithm (Memory State Program run)
open OrientFork (Request read)
open CVPRelease.Flow (Exit)
open FlagImage (Stage)
open CVP.Parameters (Schedule Fits hot cold table)
open Spec (Coeff Nearest)
open Edge (TableAt RowAt)
open GDD.Prob (eventProb)

variable {m n : ℕ} {r : Request m n} {u : Memory} {s : State} {P Z : Program}
    {T : ℕ → ℕ} {K : ℕ} {ρ δ : ℝ} {μ : PMF (Exit (Coeff n))}

/-- Only offsets 11 and 12 depend on the schedule. The continuation and
all branch addresses are common to every choice of these two literals. -/
theorem literals (pc : ℕ) (Z : Program) :
    ∃ before after : Program, before.length = 11 ∧
      ∀ c : Schedule, program pc c Z =
        before ++ ([.const 122 c.q, .const 123 c.h] ++ after) := by
  refine ⟨Transfers.program links pc, OrderFrame.image pushOps ++
    (OrientLink.program (pc+18) Z ++ OrderFrame.image popOps), rfl, ?_⟩
  intro c
  rfl

/-- All physical input conditions, with no initialization requirements on
the destination bank, the caller link, the result registers or the peak. -/
theorem from_ports
    (rows : u 241 = (m : ℤ)) (cols : u 240 = (n : ℤ))
    (matrix : u 221 = (r.matrix : ℤ)) (target : u 222 = (r.target : ℤ))
    (shift : u 158 = (r.shift : ℤ)) (left : u 159 = (r.x : ℤ))
    (countX : u 157 = (r.xs.length : ℤ)) (right : u 218 = (r.y : ℤ))
    (countY : u 41 = (r.ys.length : ℤ)) (free : u 248 = (r.F : ℤ))
    (mx : 265 ≤ r.matrix) (mxEnd : r.matrix + m*n ≤ r.F)
    (tg : 265 ≤ r.target) (tgEnd : r.target + m ≤ r.F)
    (sh : 265 ≤ r.shift) (shEnd : r.shift + n ≤ r.F)
    (lx : 265 ≤ r.x) (lxEnd : r.x + r.xs.length*n ≤ r.F)
    (ly : 265 ≤ r.y) (lyEnd : r.y + r.ys.length*n ≤ r.F)
    (originalX : TableAt u r.matrix (ScoreRAM.clearedX r.B r.t))
    (originalV : RowAt u r.target (ScoreRAM.clearedV r.B r.t))
    (lift : RowAt u r.shift (ActualTags.bitLift r.w))
    (xs : TableAt u r.x r.xs.get) (ys : TableAt u r.y r.ys.get)
    (clean : Guest.Clean r.F u) : Entry r u :=
  ⟨⟨rows,cols,matrix,target,shift,left,countX,right,countY,free⟩,
    ⟨⟨lx,lxEnd⟩,⟨ly,lyEnd⟩,⟨sh,shEnd⟩,⟨mx,mxEnd⟩,⟨tg,tgEnd⟩⟩,
    ⟨xs,ys,lift,originalX,originalV⟩,clean⟩

/-- Uniform physical call, including the particular selected row at every
supported exit and the distribution computed from the actual entry words. -/
theorem release {c : Schedule} (fit : Fits c ρ δ) (tri : Spec.Triangle Z δ) :
    ∃ T K, 0 < (K : ℕ) ∧ Signed.Calls Z T ∧
      (∀ N : ℕ, 2 ≤ N → ((T N : ℕ) : ℝ) ≤ K * (N : ℝ) ^ (3 - δ)) ∧
      ∀ {m n : ℕ} {r : Request m n} {P : Program} {s : State},
        r.c = c → Entry r s.mem → s.halted = false →
        Guest.Placed P s.pc (program s.pc c Z) →
        ∃ μ, Detailed P Z T K r s μ ∧
          Stage P s (price r P Z K s) (Orient.law c r.B r.t r.w r.xs r.ys Z T)
            (Return r Z s) μ ∧
          μ.map (fun e => read n e.state.mem) = Orient.law c r.B r.t r.w r.xs r.ys Z T ∧
          (∀ x, (μ.map (fun e => read n e.state.mem)) x =
            Orient.law c r.B r.t (WarmClear.readTag s.mem (s.mem 158).toNat n)
              (rows s.mem (s.mem 159).toNat (s.mem 157).toNat n)
              (rows s.mem (s.mem 218).toNat (s.mem 41).toNat n) Z T x) ∧
          ∀ e ∈ μ.support, e.state ∈ (run P e.ticks s).support ∧
            e.ticks ≤ price r P Z K s ∧ e.state.time ≤ s.time + price r P Z K s ∧
            e.state.pc = s.pc + (program s.pc c Z).length ∧ e.state.halted = false ∧
            e.state.mem 257 = s.mem 257 ∧
            (∀ i, 265 ≤ i → i < r.F → e.state.mem i = s.mem i) ∧
            read n e.state.mem = e.value ∧
            ∃ p f : ℕ, e.state.mem 217 = (p : ℤ) ∧ e.state.mem 225 = (f : ℤ) ∧
              265 ≤ p ∧ r.F < f ∧ p+n ≤ f ∧ f ≤ limit r ∧
              RowAt e.state.mem p e.value ∧ Guest.Clean f e.state.mem := by
  obtain ⟨T,K,pos,rate,calls⟩ := Signed.calls_of_triangle Z tri
  refine ⟨T,K,pos,calls,rate,?_⟩
  intro m n r P s eq e live here
  subst c
  obtain ⟨μ,h⟩ := detailed fit calls rate e live here
  refine ⟨μ,h,h.stage,h.read_law,?_,?_⟩
  · intro x
    exact congrArg (fun p : PMF (Coeff n) => p x) (h.from_memory e)
  intro z hz
  obtain ⟨post,time⟩ := h.stage.post z hz
  exact ⟨h.stage.segment.physical z hz,h.stage.segment.bounded z hz,time,
    by rw [length]; exact post.pc,post.live,post.link,post.prior,post.read_eq,post.span⟩

open CVP ActualTags CVP.ParityMass CVP.FixedMoves CVP.ListCard

/-- Geometry is used only for the optional success bound on the same
physical readout. The machine execution above works for arbitrary lists. -/
theorem Execution.success (h : Execution P Z T K r s μ) (fit : Fits r.c ρ δ)
    (calls : Signed.Calls Z T) {a : ℚ} {v : ℝ} {p : groupOf r.B}
    (large : CVP.Parameters.Large r.c n) (ind : LinearIndependent ℚ r.B.col) (pos : 0 < a)
    (adm : Grid.Admissible (groupOf r.B) (cold r.c n) (Real.sqrt (a : ℝ)))
    (goal : ‖origin r.t + (p : Ambient m)‖ ^ 2 = offset (groupOf r.B) (origin r.t))
    (usable : Usable r.B r.t p (tolerance r.c n a) v r.w)
    (gx : Lists.Good r.B (queries r.B r.t r.w).1 (tolerance r.c n a) (hot r.c n) (table n) r.xs)
    (gy : Lists.Good r.B (queries r.B r.t r.w).2 (tolerance r.c n a) (hot r.c n) (table n) r.ys) :
    7/24 ≤ eventProb (μ.map fun e => read n e.state.mem) {x | Nearest r.B r.t x} := by
  rw [h.read_law]
  exact Orient.success fit large ind pos adm goal usable gx gy calls

#print axioms ops
#print axioms pushOps
#print axioms popOps
#print axioms handoff
#print axioms push
#print axioms pop
#print axioms program
#print axioms literals
#print axioms length
#print axioms from_ports
#print axioms handoff_runs
#print axioms transfer
#print axioms push_runs
#print axioms pop_runs
#print axioms start
#print axioms finish
#print axioms execute
#print axioms search
#print axioms uniform
#print axioms detailed
#print axioms Detailed.sparse
#print axioms Detailed.dense
#print axioms Selection.both
#print axioms Selection.missing
#print axioms Selection.tie
#print axioms Return.signed
#print axioms Execution.row_mass
#print axioms Execution.receipt
#print axioms Execution.resume
#print axioms fee_eq
#print axioms fee_bound
#print axioms rate
#print axioms release
#print axioms Execution.success
#print axioms Boundary.oversized
#print axioms Boundary.dense_entry
#print axioms Boundary.dense_zero
#print axioms Boundary.dense_alias
#print axioms Boundary.cutoff
#print axioms Boundary.right_empty
end CVPRelease.PairEnd
