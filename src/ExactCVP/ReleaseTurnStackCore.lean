import ExactCVP.ReleaseSpill
import ExactCVP.ReleaseTransfers
import ExactCVP.ReleaseFlagStage
import ExactCVP.ReleaseTrialGate
import ExactCVP.ReleaseOrientFork

/-! # Placement, exact price and observations of straight-line stack fragments -/

namespace CVPRelease.TurnStack

open LinftySVP.Algorithm (Program State Memory run run_add bits addressBits)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length Op)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spill (Reg Checked)

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Algorithm.LinkedBounds

def image (os : Ops) : Program := fragment ctl (lowered (block os)) 0

theorem fixed (os : Ops) (pc : ℕ) :
    fragment ctl (lowered (block os)) pc = image os := WalkAdvance.block_fixed os pc 0

theorem size (os : Ops) : (lowered (block os)).size = os.length :=
  (fragment_length ctl _ 0).symm.trans (ScheduleRAM.block_length os 0)

theorem length (os : Ops) : (image os).length = os.length :=
  ScheduleRAM.block_length os 0

theorem embedded (os : Ops) (before after : Program) :
    Guest.Placed (before ++ image os ++ after) before.length (image os) := by
  intro i hi
  rw [List.getElem?_append_left (by rw [List.length_append]; omega),
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

/-- The window is a bound on operands and addresses. It allocates no storage. -/
def win (top w : ℕ) : Window := ⟨258, top, w, by decide⟩

def cost (top w k : ℕ) : ℕ := (1 + 3 * addressBits top + (w + addressBits top + 3)^2) * k

theorem price_eq (top w k : ℕ) : (win top w).unit 0 * k = cost top w k := by
  rw [Window.unit, Window.env, price, Nat.max_zero]
  rfl

variable {W : Window} {os : Ops} {E : Finset ℕ} {P : Program} {s t z : State}
    {top w i : ℕ} {m u : Memory}

/-- The exact clock, prefix guarantee and library run all use the same return state. -/
structure Paid (P : Program) (os : Ops) (top w : ℕ) (E : Finset ℕ) (s t : State) : Prop where
  start : s.halted = false
  site : Guest.Placed P s.pc (image os)
  checked : Checked (win top w) os s.mem t.mem E
  next : t.pc = s.pc + os.length
  path : Clear.Path P s t os.length (Clear.blockCharge os s.mem) E
  span : ∀ L, s.pc + os.length ≤ L → Span (win top w) L P s t os.length

theorem placed (a : Checked (win top w) os s.mem u E)
    (live : s.halted = false) (here : Guest.Placed P s.pc (image os)) :
    ∃ t, Paid P os top w E s t ∧ t.mem = u := by
  have loc : At P s.pc (fragment ctl (lowered (block os)) s.pc) := by
    rw [fixed]
    exact here
  obtain ⟨t, mem, pc, running, spans⟩ := a.exactRun.steps s rfl
  have trace := spans P live loc
  have actual := (trace _ le_rfl).run
  rw [size] at pc trace
  exact ⟨t, ⟨live, here, mem.symm ▸ a, pc,
    ⟨actual, running live, Clear.block_time a.safe live loc actual,
      a.exactRun.writes P s rfl live loc⟩, trace⟩, mem⟩

theorem noBit (a : safeBlock W os m) : ∀ op ∈ os, ∀ d, op.lower bank 0 ≠ .fairBit d := by
  induction os generalizing m with
  | nil => simp
  | cons op os ih =>
    intro x h
    rcases List.mem_cons.mp h with rfl | hx
    · exact a.1
    · exact ih a.2.2 x hx

namespace Paid
variable (a : Paid P os top w E s t)
include a

theorem live : t.halted = false := a.path.live
theorem run_eq : run P os.length s = PMF.pure t := a.path.run_eq
theorem clock : t.time = s.time + Clear.blockCharge os s.mem := a.path.time
theorem time : t.time ≤ s.time + cost top w os.length := by
  rw [a.clock, ← price_eq]
  exact Nat.add_le_add_left (WalkAdvance.charge_bound a.checked.safe) _

theorem localRun : FlagImage.Local P s t (cost top w os.length) :=
  ⟨⟨_, Nat.le_mul_of_pos_left _ (by omega), a.run_eq⟩, a.time, a.live⟩

theorem library :
    Runs (win top w) (block os) s.mem os.length E (fun v => v = t.mem) :=
  a.checked.exactRun.runs rfl

theorem written : PrefixIn (block os) s.mem os.length E := a.checked.exactRun.writes
theorem writes : WritePrefix P s os.length E := a.path.writes
theorem frame : SameOutside E s.mem t.mem := a.path.frame

theorem prefix_frame (hi : i ≤ os.length) (seen : z ∈ (run P i s).support) :
    SameOutside E s.mem z.mem := a.writes.frame i hi z seen

theorem resume (k : ℕ) : run P (os.length + k) s = run P k t := by
  rw [run_add, a.run_eq, PMF.pure_bind]

theorem bounds : PrefixBounds P s os.length top ((win top w).env 0).width :=
  WalkAdvance.block_prefix a.checked.safe a.start (by rw [fixed]; exact a.site)

theorem log : Chunks.Follows P s (Chunks.blockLog os s.mem) :=
  Chunks.follows_block os (noBit a.checked.safe) a.start (by rw [fixed]; exact a.site)

end Paid

#print axioms image
#print axioms win
#print axioms cost
#print axioms placed
#print axioms Paid.localRun
#print axioms Paid.library
#print axioms Paid.log
#print axioms Paid.bounds

end CVPRelease.TurnStack
