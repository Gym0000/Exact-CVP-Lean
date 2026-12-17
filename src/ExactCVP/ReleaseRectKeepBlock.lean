import ExactCVP.ReleaseRectKeepCode

/-! # Exact clock and write guarantees for a placed straight-line block -/
namespace CVPRelease.RectKeep

open LinftySVP.Algorithm (Memory State Program run bits addressBits WellFormed)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RectSetup (Bank Raw Space Ports Payload rowWidth coeffWidth)
open RecoverRows (Answer)
open CVPRelease.Flow
open CVP.Parameters (Schedule Fits)
open CVP.Parameters renaming block → exponent

variable {W : Window} {os : Ops} {k : ℕ} {E : Finset ℕ} {H : Program}
  {s t : State} {m u : Memory}

def budget (W : Window) (k : ℕ) : Adaptive.Charge := ⟨k, W.unit 0 * k⟩

/-- Both the library witness and the charged move terminate in the very same state.
The clock records the sum of the actual prices in execution order. -/
structure BlockRun (W : Window) (os : Ops) (k : ℕ) (E : Finset ℕ)
    (H : Program) (s t : State) : Prop where
  start : s.halted = false
  site : Guest.Placed H s.pc (image os)
  checked : Spill.Checked W os s.mem t.mem E
  length : os.length = k
  pc : t.pc = s.pc+k
  paid : Adaptive.Move H E (budget W k) s t ⟨k, Clear.blockCharge os s.mem⟩

theorem place (check : Spill.Checked W os s.mem u E) (len : os.length = k)
    (live : s.halted = false) (site : Guest.Placed H s.pc (image os)) :
    ∃ t, BlockRun W os k E H s t ∧ t.mem = u := by
  have loc : At H s.pc (fragment ctl (lowered (block os)) s.pc) := by
    rw [WalkAdvance.block_fixed os s.pc 0]
    exact site
  obtain ⟨t, ret, eq⟩ := Incumbent.place check.exactRun live loc le_rfl
  have clock := Clear.block_time check.safe live loc ret.span.run
  have pc := ret.pc
  have size := (fragment_length ctl (lowered (block os)) 0).symm.trans
    (ScheduleRAM.block_length os 0)
  rw [size, len] at pc
  have path := ret.span.run
  have pre := ret.writes
  have price := WalkAdvance.charge_bound check.safe
  rw [len] at pre path price
  exact ⟨t, ⟨live, site, eq.symm ▸ check, len, pc,
    ⟨⟨path, ret.live, clock, pre⟩, le_rfl, price⟩⟩, eq⟩

namespace BlockRun

variable (e : BlockRun W os k E H s t)
include e

theorem exactRun : Edge.ExactRun W (block os) s.mem t.mem k E :=
  e.length ▸ e.checked.exactRun

theorem runs : Runs W (block os) s.mem k E (fun u => u = t.mem) :=
  e.exactRun.runs rfl

theorem writes : PrefixIn (block os) s.mem k E := e.exactRun.writes

theorem frame : SameOutside E s.mem t.mem := e.checked.frame

theorem run_eq : run H k s = PMF.pure t := e.paid.path.run_eq

theorem clock : t.time = s.time + Clear.blockCharge os s.mem := e.paid.path.time

theorem time : t.time ≤ s.time + W.unit 0 * k :=
  e.clock.le.trans (Nat.add_le_add_left e.paid.bound.2 _)

theorem live : t.halted = false := e.paid.path.live

theorem well (wf : WellFormed s) : WellFormed t := e.paid.well wf

theorem prefix_frame (j : ℕ) (hj : j ≤ k) (v : State) (hv : v ∈ (run H j s).support) :
    SameOutside E s.mem v.mem := e.paid.path.writes.frame j hj v hv

end BlockRun

#print axioms place
#print axioms BlockRun.runs
#print axioms BlockRun.clock
#print axioms BlockRun.prefix_frame

end CVPRelease.RectKeep

