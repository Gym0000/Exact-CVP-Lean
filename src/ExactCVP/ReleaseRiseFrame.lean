import ExactCVP.ReleaseSpill
import ExactCVP.ReleaseTransfers
import ExactCVP.ReleaseForestRun
import ExactCVP.ReleaseLayerOriginal
import ExactCVP.ReleaseSpineRise
import ExactCVP.ReleaseTabAllocate
import ExactCVP.ReleaseFlagStage
import ExactCVP.ReleaseRiseFramePrice
import ExactCVP.ReleaseRiseFrameCoin

/-!
# One projected emission on the ascending chain

The two fixed fragments surround one positioned worker. The worker starts
31 instructions after entry and falls through to the 31-instruction suffix.
The nine cells are left allocated. The returned frontier is exactly the
one selected by the worker.

* `program` takes any absolute-PC slot. `wrap` is the corresponding Text
  construction. `program_relocate`, `primitive_relocate`, and `text_relocate`
  give the origin laws when the slot itself admits relocation.
* `emit_runs` composes deterministic library judgments. `wrap_exact` also
  gives the exact prefix guarantee when the worker has exact fuel.
* `placed` is the deterministic endpoint theorem. `stage` lifts an arbitrary
  input law, with an explicit coupling at the increased tick count.
  `release` includes the descriptor and metadata handoff. `conditional`
  composes with the preceding child stage, and `grow` specializes the law
  to a full projected emission in the recursive plan.
* `selecting_stage` implements the selector part of the slot. The remaining
  hypothesis there concerns production of the unselected raw forest.
* `Prologue.access`, `Epilogue.access`, `Prologue.store`, `Epilogue.load`
  and `Epilogue.before_load` concern the executing host. The interval and
  link requirement on the worker is only an endpoint condition.
* `Branch.clock` is an equality. `Ascending.price` and `time_formula` give
  linear bounds using the original fields and the worker output widths.

Compile files with stem ReleaseRiseFrame in suffix order Code, Moves,
Memory, Runs, Placed, Control, Rows, Branch, Stage, Chain, Conditional,
Projected, Selector, Access, Price, Transient, Linked, Empty, Coin,
then this file.
-/

namespace CVPRelease.RiseFrame

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured (SameOutside At fragment fragment_seq fragment_length)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spill (Reg)
open Spec (Coeff)
open FlagImage (Local Stage)

variable {F G R k w i j : ℕ} {m u v a b : Memory} {W : Window}
  {H : Program} {s t x y z : State} {xs : List (Coeff k)}
variable {slot : Slot} {n r budget : ℕ}
open CVPRelease.Flow (Exit Segment)

variable {p : PMF (List (Coeff k))} {μ : PMF (Exit (List (Coeff k)))}
open Spine (Frame)
open PickScan (Fraction)
open SpineRAM (top)
variable {N d l old : ℕ} {q : Fraction} {fs : List (Frame N)} {hj : j < fs.length}
  {ch : List (Coeff l)}

variable {M : Metadata} {hi : i+1 < fs.length}

/-- A complete deterministic Text call. E is the worker's own write
allowance. It need not exclude the nine spill addresses or the link. -/
theorem emit_runs {worker : Text} {E : Finset ℕ}
    (h : Input F m) (room : F+9 ≤ W.hi) (wide : savedWidth m ≤ W.width)
    (mid : ∀ a, Call F m a → Runs W worker a n E (fun b =>
      Kept F a b ∧ outputWidth b ≤ W.width ∧ ∃ G R, Selected F G R xs b)) :
    Runs W (wrap worker) m (31+(n+31)) (footprint F E)
      (fun v => ∃ G R, Output F G R m xs v ∧ SameOutside (changes F G) m v ∧
        readback k v = xs) := by
  apply (wrap_runs (post := fun _ b => ∃ G R, Selected F G R xs b) h room wide mid).result
  rintro v _ ⟨_,_,_,_,⟨G,R,sel⟩,back⟩
  have out := back.output sel
  exact ⟨G,R,out,out.caller h.clean,out.toChild.read⟩

/-- On one realized child, the only supplied time budget is the worker's.
The three copy sources have width at most r. The caller needs no bounds on
the old link, the discarded descriptor or any other scratch word. -/
theorem release (h : Ascending M d F old q fs i hi ch s.mem)
    (live : s.halted = false) (site : Guest.Placed H s.pc (program slot s.pc))
    (body : ∀ x : State, x.pc = s.pc+31 → x.halted = false → Call F s.mem x.mem →
      Ascending M d (F+9) old q fs i hi ch x.mem → Guest.Placed H x.pc (slot x.pc) →
      ∃ μ, Stage H x budget p (Bounded F (x.pc+(slot x.pc).length) r x.mem) μ) :
    let w := metadataWidth M N d (i+1)
    let fee := budget + 1141 + 38 * addressBits F + 18*w + 3*r
    ∃ ν, Stage H s fee p (Delivered H slot F s) ν ∧
      ν.map (fun e => readback k e.state.mem) = p ∧
      (∀ e ∈ ν.support,
        let z := e.state
        z.pc = s.pc + (program slot s.pc).length ∧ z.halted = false ∧
        z.time ≤ s.time + fee ∧ Next M d q fs (i+1) e.value z.mem ∧
        z.mem 205 = (N : ℤ) ∧ z.mem 217 = (top d (i+1) : ℤ) ∧
        z.mem 218 = ((i+1 : ℕ) : ℤ) ∧ z.mem 168 = (e.value.length : ℤ) ∧
        Prior F s.mem z.mem ∧
        ∃ G R, Output F G R s.mem e.value z.mem ∧ SameOutside (changes F G) s.mem z.mem ∧
          WordsAt z.mem R (cw e.value)) ∧
      ∃ x μ, Prologue H F s x ∧ Ascending M d (F+9) old q fs i hi ch x.mem ∧
        Stage H x budget p (Bounded F (resumePC slot s.pc) r x.mem) μ ∧
        ∃ f, ν = μ.map (extend f) ∧
          ∀ e ∈ μ.support, Branch H slot F e.ticks s x e.state (f e) e.value := by
  intro w fee
  have worker : Worker H slot F r budget s p :=
    fun x pc on call => body x pc on call (h.at_call call)
  obtain ⟨ν,run,read,x,μ,pre,mid,coupling⟩ := stage h.entry live site worker
  have eq : timeBound F (savedWidth s.mem) r budget = fee := by
    rw [time_formula,h.width]
  rw [eq] at run
  refine ⟨ν,run,read,?_,x,μ,pre,h.at_call pre.call,mid,coupling⟩
  intro e he
  obtain ⟨result,time⟩ := run.post e he
  obtain ⟨ready,rank,ptr,left,count,prior⟩ := h.returned result
  obtain ⟨G,R,out⟩ := result.2.2.1
  exact ⟨result.1,result.2.1,time,ready,rank,ptr,left,count,prior,
    G,R,out,out.caller h.entry.clean,out.words⟩

-- Executable instructions and images.
#print axioms fields
#print axioms free
#print axioms link
#print axioms publish
#print axioms outputs
#print axioms capture
#print axioms enter
#print axioms leave
#print axioms wrap
#print axioms enterCode
#print axioms leaveCode
#print axioms program
#print axioms resumePC
#print axioms shift
#print axioms primitive
#print axioms selecting
#print axioms Boundary.slot
#print axioms Boundary.toss

-- Placement, resources, composition and the actual ascent interface.
#print axioms save_valid
#print axioms restore_valid
#print axioms outputs_valid
#print axioms program_length
#print axioms sites
#print axioms wrap_image
#print axioms program_relocate
#print axioms primitive_relocate
#print axioms text_relocate
#print axioms entry_path
#print axioms exit_path
#print axioms enter_runs
#print axioms leave_runs
#print axioms wrap_runs
#print axioms wrap_exact
#print axioms emit_runs
#print axioms enter_placed
#print axioms leave_placed
#print axioms Prologue.control
#print axioms Prologue.access
#print axioms Prologue.store
#print axioms Epilogue.control
#print axioms Epilogue.access
#print axioms Epilogue.before_load
#print axioms Epilogue.load
#print axioms Branch.clock
#print axioms Branch.time
#print axioms Ascending.width
#print axioms Ascending.price
#print axioms Ascending.at_call
#print axioms Ascending.projected
#print axioms Ascending.returned
#print axioms Output.frame
#print axioms Output.words
#print axioms Output.caller
#print axioms placed
#print axioms compose
#print axioms stage
#print axioms conditional
#print axioms grow
#print axioms selecting_stage
#print axioms release
#print axioms Boundary.linked
#print axioms Boundary.empty
#print axioms Boundary.randomized

end CVPRelease.RiseFrame
