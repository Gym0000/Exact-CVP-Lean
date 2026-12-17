import ExactCVP.ReleaseOrderFrameReturn

/-! # Fixed execution, placement and price of the frame fragments -/

namespace CVPRelease.OrderFrame

open LinftySVP.Algorithm (Memory Program State run run_add bits addressBits)
open LinftySVP.Algorithm.Structured (At fragment fragment_length SameOutside Op)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open Spec (Coeff)

/-- A single physical witness carries evaluation, precise fuel and billing,
bounds at each fetched instruction, and the library span at every PC limit. -/
structure Execution (H : Program) (os : Ops) (m : Memory) (f : ℕ)
    (E : Finset ℕ) (s t : State) : Prop where
  start : s.halted = false
  site : Guest.Placed H s.pc (image os)
  check : Spill.Checked (window m f) os s.mem t.mem E
  next : t.pc = s.pc + os.length
  path : Clear.Path H s t os.length (Clear.blockCharge os s.mem) E
  bounds : PrefixBounds H s os.length f ((window m f).env 0).width
  span : ∀ L, s.pc + os.length ≤ L → Span (window m f) L H s t os.length

variable {H : Program} {os : Ops} {m u a b : Memory} {F f p n w k : ℕ}
  {E : Finset ℕ} {s t z : State} {q : Pass} {x : Option (Coeff n)}

theorem placed (c : Spill.Checked (window m f) os s.mem u E)
    (live : s.halted = false) (site : Guest.Placed H s.pc (image os)) :
    ∃ t, Execution H os m f E s t ∧ t.mem = u := by
  have loc : At H s.pc (fragment ctl (lowered (block os)) s.pc) := by
    rw [fixed]
    exact site
  obtain ⟨t, eq, pc, alive, span⟩ := c.exactRun.steps s rfl
  have actual := (span H live loc _ le_rfl).run
  have time := Clear.block_time c.safe live loc actual
  have wr := c.exactRun.writes H s rfl live loc
  have bounds := WalkAdvance.block_prefix c.safe live loc
  rw [text_size] at pc span
  exact ⟨t, ⟨live, site, eq.symm ▸ c, pc, ⟨actual, alive live, time, wr⟩,
    bounds, span H live loc⟩, eq⟩

namespace Execution

variable (e : Execution H os m f E s t)
include e

theorem library : Runs (window m f) (block os) s.mem os.length E (fun u => u = t.mem) :=
  e.check.exactRun.runs rfl

theorem written : PrefixIn (block os) s.mem os.length E := e.check.exactRun.writes

theorem prefix_writes : WritePrefix H s os.length E := e.path.writes

theorem frame : SameOutside E s.mem t.mem := e.path.frame

theorem prefix_frame (hk : k ≤ os.length) (seen : z ∈ (run H k s).support) :
    SameOutside E s.mem z.mem := e.prefix_writes.frame _ hk _ seen

theorem run_eq : run H os.length s = PMF.pure t := e.path.run_eq

theorem resume (j : ℕ) : run H (os.length + j) s = run H j t := by
  rw [run_add, e.run_eq, PMF.pure_bind]

theorem clock : t.time = s.time + Clear.blockCharge os s.mem := e.path.time

theorem bill_le : Clear.blockCharge os s.mem ≤ fee os.length (savedBits m) (addressBits f) :=
  (WalkAdvance.charge_bound e.check.safe).trans_eq (unit_fee ..)

theorem paid : t.time ≤ s.time + fee os.length (savedBits m) (addressBits f) :=
  e.clock.le.trans (Nat.add_le_add_left e.bill_le _)

theorem physical : FlagImage.Local H s t (fee os.length (savedBits m) (addressBits f)) := by
  refine ⟨⟨os.length, ?_, e.run_eq⟩, e.paid, e.path.live⟩
  exact Nat.le_mul_of_pos_left _ (by omega)

end Execution

theorem start_runs (h : Entry F m) :
    Runs (window m (free F)) startText m 44 (startWrites F)
      (fun u => Ready F (free F) m u ∧ ∀ i < 4, u (F+i) = 0) ∧
    PrefixIn startText m 44 (startWrites F) := by
  obtain ⟨_, c, out⟩ := start_checked h
  exact ⟨c.exactRun.runs out, c.exactRun.writes⟩

theorem return_runs (q : Pass) (r : Ready F p m a) (h : Completed p f w a b x) :
    Runs (window m f) (block (returnOps q)) b 49 (returnWrites q F) (Published q F f m b) ∧
    PrefixIn (block (returnOps q)) b 49 (returnWrites q F) := by
  obtain ⟨_, c, out⟩ := return_checked q r h
  exact ⟨c.exactRun.runs out, c.exactRun.writes⟩

/-- Entry consumes no initialized temporary or prior link. -/
theorem start_placed (h : Entry F s.mem) (live : s.halted = false)
    (site : Guest.Placed H s.pc startCode) :
    ∃ t, Execution H startOps s.mem (free F) (startWrites F) s t ∧
      Ready F (free F) s.mem t.mem ∧ (∀ i < 4, t.mem (F+i) = 0) := by
  obtain ⟨u, c, out⟩ := start_checked h
  obtain ⟨t, e, eq⟩ := placed c live site
  exact ⟨t, e, eq.symm ▸ out⟩

theorem return_placed (q : Pass) (r : Ready F p m a) (h : Completed p f w a s.mem x)
    (live : s.halted = false) (site : Guest.Placed H s.pc (image (returnOps q))) :
    ∃ t, Execution H (returnOps q) m f (returnWrites q F) s t ∧ Published q F f m s.mem t.mem := by
  obtain ⟨u, c, out⟩ := return_checked q r h
  obtain ⟨t, e, eq⟩ := placed c live site
  exact ⟨t, e, eq.symm ▸ out⟩

theorem between_placed (r : Ready F p m a) (h : Completed p f w a s.mem x)
    (live : s.halted = false) (site : Guest.Placed H s.pc betweenCode) :
    ∃ t, Execution H (returnOps .first) m f (returnWrites .first F) s t ∧
      Published .first F f m s.mem t.mem ∧ Ready F f m t.mem := by
  obtain ⟨t, e, out⟩ := return_placed .first r h live site
  exact ⟨t, e, out, out.ready⟩

theorem finish_placed (r : Ready F p m a) (h : Completed p f w a s.mem x)
    (live : s.halted = false) (site : Guest.Placed H s.pc finishCode) :
    ∃ t, Execution H (returnOps .second) m f (returnWrites .second F) s t ∧
      Published .second F f m s.mem t.mem ∧ t.mem 222 = (F : ℤ) ∧ t.mem 225 = (f : ℤ) ∧
      ∀ i, Caller i → t.mem i = m i := by
  obtain ⟨t, e, out⟩ := return_placed .second r h live site
  exact ⟨t, e, out, out.base, out.port, out.restored⟩

/-- During both returns even the transient writes protect the link,
saved cells, old high prefix, opposite descriptor and clean suffix. -/
theorem return_prefix (e : Execution H (returnOps q) m f (returnWrites q F) s t)
    (hk : k ≤ 49) (seen : z ∈ (run H k s).support)
    (i : ℕ) (lo : 257 ≤ i) (away : i < F+offset q ∨ F+offset q+2 ≤ i) :
    z.mem i = s.mem i :=
  e.prefix_frame hk seen _ (by rw [mem_return, Caller]; omega)

theorem start_prefix (e : Execution H startOps m f (startWrites F) s t)
    (hk : k ≤ 44) (seen : z ∈ (run H k s).support)
    (i : ℕ) (lo : 258 ≤ i) (away : i < F+4 ∨ free F ≤ i) : z.mem i = s.mem i :=
  e.prefix_frame hk seen _ (by rw [mem_start]; omega)

#print axioms placed
#print axioms Execution.library
#print axioms Execution.written
#print axioms Execution.prefix_writes
#print axioms Execution.frame
#print axioms Execution.prefix_frame
#print axioms Execution.run_eq
#print axioms Execution.resume
#print axioms Execution.clock
#print axioms Execution.bill_le
#print axioms Execution.paid
#print axioms Execution.physical
#print axioms start_runs
#print axioms return_runs
#print axioms start_placed
#print axioms return_placed
#print axioms between_placed
#print axioms finish_placed
#print axioms return_prefix
#print axioms start_prefix

end CVPRelease.OrderFrame
