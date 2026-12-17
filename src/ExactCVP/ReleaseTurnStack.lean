import ExactCVP.ReleaseSpill
import ExactCVP.ReleaseTransfers
import ExactCVP.ReleaseFlagStage
import ExactCVP.ReleaseTrialGate
import ExactCVP.ReleaseOrientFork
import ExactCVP.ReleaseTurnStackTests

/-!
# Paid nested caller frames for repeated CVP trials

* `push` saves the signed word at 257 followed by the caller's register list.
  `pop` reads 257 indirectly, restores the parent and bank, then copies 225 to 212.
  Each side takes exactly `8 + 3 * rs.length` ticks. The frontier advances
  across calls. No frame or returned row needs to be erased.
* `physical` wraps a charged stochastic stage. `CallRun.account` gives the
  actual time equation and polynomial bound for each supported exit.
  `push_link`, `push_store`, `pop_link` and `pop_load` identify fetched accesses.
  `call_runs` and `bridge_runs` are the deterministic library interfaces.
* `stack_stage` handles a list of banks. `Layers.duration` recovers the inner
  physical execution. The guest may overwrite protected words temporarily.
* `bridge_stage` saves the link at the incoming 129 and restores it using
  the returned 129. `switch_stage` connects it to the stack via a paid transfer.
  `outer_fork` applies this to the actual orientation text.
* `outer_trial` obtains the stack entry from `Positions.Ready` and recovers
  both the selected row and the trial law from the returned physical memory.
  `outer` has 42 words. `extended` adds all 38 optional words.
-/

namespace CVPRelease.TurnStack

open LinftySVP.Algorithm (Program State Memory run run_add bits addressBits)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length Op)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spill (Reg Checked)

open CVPRelease.Flow (Exit Segment)
open FlagImage (Stage)
open Spec (Coeff)
open OrientFork (Resident)

open CVP.Parameters (Schedule)
open Spec (Basis)
open Greedy (Tapes replay)

variable {F B m n k : ℕ} {rs : List Reg} {P Z : Program} {s : State} {body : Text}
    {p : PMF (Coeff n)} {T : ℕ → ℕ}

/-- An optional root prologue, including actual zero initialization of the link. -/
theorem root (entry : Entry F s.mem) (live : s.halted = false)
    (here : At P s.pc (code (block init) s.pc)) :
    ∃ a, Paid P init 258 0 {20, 21, 257} s a ∧ a.mem 257 = 0 ∧ Entry F a.mem ∧
      ∀ rs, Valid rs → ∀ r ∈ rs, a.mem r.val = s.mem r.val := by
  unfold code at here
  rw [fixed] at here
  obtain ⟨a, pre, old⟩ := init_placed live here
  have high := entry.high
  refine ⟨a, pre, old, ⟨high, (pre.frame _ (by decide)).trans entry.cursor,
    fun j hj => (pre.frame _ (by simp; omega)).trans (entry.clean _ hj)⟩, ?_⟩
  intro rs ok r hr
  exact pre.frame _ (fun h => ok.away hr ((by decide : ({20, 21, 257} : Finset ℕ) ⊆ control) h))

/-- The return-width maximum is taken over actual supported exits. The sharper
bound below uses only the returned pointer of this path and the original frame. -/
theorem physical (ok : Valid rs) (entry : Entry F s.mem) (live : s.halted = false)
    (here : At P s.pc (code (call rs body) s.pc))
    (middle : ∀ a : State, a.halted = false → a.pc = s.pc + ticks rs →
      Pushed F rs s.mem a.mem → Entry (top F rs) a.mem → At P a.pc (code body a.pc) →
      ∃ μ, Stage P a B p (Ends body a (top F rs)) μ) :
    ∃ a μ ν, CallRun P rs body s F p a B μ ν ∧
      ν.map (fun e => OrientFork.read n e.state.mem) = p ∧
      (∀ N ≥ allowance F rs (width rs s.mem) B (returnWidth μ),
        run P N s = ν.bind fun e => run P (N-e.ticks) e.state) ∧
      ∀ e ∈ ν.support, Done rs body s F e.value e.state ∧
        ∃ g ∈ μ.support, e.value = g.value ∧ e.ticks = ticks rs + (g.ticks + ticks rs) ∧
          e.state.time ≤ s.time + (g.state.time - a.time) +
            overhead rs.length (max (width rs s.mem) (bits (g.state.mem 225)))
              (addressBits (top F rs)) ∧
          e.state.mem 217 = g.state.mem 217 ∧ e.state.mem 225 = g.state.mem 225 ∧
          e.state.mem 212 = g.state.mem 225 ∧ ∀ j, 258 ≤ j → e.state.mem j = g.state.mem j := by
  obtain ⟨a, μ, ν, path⟩ := call_stage (p := p) (B := B) ok entry live here
    (fun a pre => middle a pre.live (by rw [pre.next, push_length]))
  refine ⟨a, μ, ν, path, read_law path.stage, path.stage.segment.resume, ?_⟩
  intro e he
  obtain ⟨g, hg, val, tick, _, cost, fields⟩ := path.account ok e he
  exact ⟨(path.stage.post e he).1, g, hg, val, tick, cost, fields⟩

/-- The fork is entered at pc+141 with first free F+44. The orientation slot
is required only on strict excess, at the adjusted frontier and actual PC. -/
theorem outer_fork {r : OrientFork.Request m n} {cap : OrientFork.Caps}
    (entry : Entry r.F s.mem) (raw : OrientFork.Raw r s.mem) (live : s.halted = false)
    (here : At P s.pc (code (outerFork body) s.pc))
    (slot : r.cutoff < r.count →
      OrientFork.Supplies (lifted r outer) body cap Z T P (s.pc + 141)) :
    ∃ a μ ν, CallRun P outer (adapt (OrientFork.program body)) s r.F (r.law Z T) a
        (forkCost r outer body s.pc cap) μ ν ∧
      ν.map (fun e => OrientFork.read n e.state.mem) = r.law Z T ∧
      ∀ e ∈ ν.support, e.state.halted = false ∧
        e.state.pc = s.pc + (583 + (lowered body).size) ∧
        Resumed r.F outer s.mem e.value e.state.mem := by
  obtain ⟨a, μ, ν, path⟩ := fork_stage outer_valid entry raw live here slot
  refine ⟨a, μ, ν, path, read_law path.stage, fun e he => ?_⟩
  have g := (path.stage.post e he).1
  exact ⟨g.live, g.pc.trans (congrArg (s.pc + ·) (outer_lengths body).2.2.2), g.result⟩

/-- At the actual trial gate the old parent is unrestricted. In particular no
saved register needs a guest preservation or width hypothesis. -/
theorem outer_trial {c : Schedule} {A : Basis m n} {t : Fin m → ℚ} {x : Tapes n}
    {us : List (Coeff n)} {law : PMF (Coeff k)}
    (input : Positions.Ready c A t x us s) (here : At P s.pc (code (outerCall body) s.pc))
    (middle : ∀ a : State, a.halted = false → a.pc = s.pc+134 →
      Pushed (s.mem 212).toNat outer s.mem a.mem → Entry ((s.mem 212).toNat+43) a.mem →
      At P a.pc (code body a.pc) →
      ∃ μ, Stage P a B law (Ends body a ((s.mem 212).toNat+43)) μ) :
    ∃ a μ ν, CallRun P outer body s (s.mem 212).toNat law a B μ ν ∧
      ν.map (fun e => OrientFork.read k e.state.mem) = law ∧
      ∀ e ∈ ν.support, Done outer body s (s.mem 212).toNat e.value e.state ∧
        (∃ G, Entry G e.state.mem ∧ Stock G n e.state.mem ∧ (s.mem 212).toNat + 43 ≤ G) ∧
        ∀ Z T, Positions.walk (replay A x n).basis t e.state.mem c Z T =
          StreamGate.walk (replay A x n).basis t c Z T us := by
  obtain ⟨a, μ, ν, path, read⟩ := outer_stage (ready input).1 input.live here middle
  refine ⟨a, μ, ν, path, read, fun e he => ?_⟩
  have g := (path.stage.post e he).1
  obtain ⟨G, le, again, _⟩ := g.result.again (ready input).1.high
  exact ⟨g, ⟨G, again, g.result.stock (ready input).2 (by unfold top at le; omega), le⟩,
    fun Z T => (trial_return input g.result Z T).2⟩

#print axioms ptr
#print axioms link
#print axioms unlink
#print axioms publish
#print axioms advance
#print axioms backup
#print axioms recover
#print axioms feed
#print axioms adapt
#print axioms wrap
#print axioms outer
#print axioms init
#print axioms image
#print axioms push
#print axioms pop
#print axioms call
#print axioms code
#print axioms stack
#print axioms bridge
#print axioms switchCall
#print axioms fork
#print axioms outerPush
#print axioms outerPop
#print axioms outerCall
#print axioms outerFork
#print axioms extended
#print axioms root
#print axioms push_runs
#print axioms pop_runs
#print axioms call_runs
#print axioms bridge_runs
#print axioms Paid.clock
#print axioms Paid.written
#print axioms Paid.prefix_frame
#print axioms Paid.bounds
#print axioms push_link
#print axioms pop_link
#print axioms push_store
#print axioms pop_load
#print axioms backup_trace
#print axioms recover_trace
#print axioms CallRun.account
#print axioms physical
#print axioms bridge_stage
#print axioms switch_stage
#print axioms nested
#print axioms stack_stage
#print axioms Layers.duration
#print axioms outer_fork
#print axioms outer_trial
#print axioms Boundary.signed
#print axioms Boundary.exclusions
#print axioms Boundary.empty
#print axioms Boundary.order
#print axioms Boundary.sparse

end CVPRelease.TurnStack
