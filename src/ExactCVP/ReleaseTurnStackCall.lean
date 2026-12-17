import ExactCVP.ReleaseTurnStackStage

/-! # Nested calls on the same host, including variable-duration guests -/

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


def call (rs : List Reg) (body : Text) : Text := wrap (pushOps rs) body (popOps rs)
def bridge (body : Text) : Text := wrap backup body recover

theorem call_size (rs : List Reg) (body : Text) :
    (lowered (call rs body)).size = ticks rs + ((lowered body).size + ticks rs) := by
  rw [call, wrap_size, push_length, pop_length]

theorem bridge_size (body : Text) :
    (lowered (bridge body)).size = 5 + ((lowered body).size + 5) := wrap_size ..

/-- Only the proof budget depends on the guest exits. -/
def allowance (F : ℕ) (rs : List Reg) (w B R : ℕ) :=
  cost (top F rs) w (ticks rs) + (B + cost (top F rs) (max w R) (ticks rs))

def bridgeCost (H w B : ℕ) := cost (H+1) w 5 + (B + cost (H+1) w 5)

structure Ends {n : ℕ} (body : Text) (s : State) (F : ℕ) (x : Coeff n) (b : State) : Prop where
  live : b.halted = false
  pc : b.pc = finish body s.pc
  result : Returned F s.mem x b.mem

structure SwitchEnds {n : ℕ} (body : Text) (s : State) (H : ℕ) (x : Coeff n) (b : State) : Prop where
  live : b.halted = false
  pc : b.pc = finish body s.pc
  result : SwitchExit H s.mem b.mem
  row : Resident (H+1) x b.mem

structure Done {n : ℕ} (rs : List Reg) (body : Text) (s : State) (F : ℕ)
    (x : Coeff n) (t : State) : Prop where
  live : t.halted = false
  pc : t.pc = finish (call rs body) s.pc
  result : Resumed F rs s.mem x t.mem

variable {F H B n R : ℕ} {rs : List Reg} {body : Text} {P : Program} {s a b t : State}
    {p : PMF (Coeff n)} {μ ν : PMF (Exit (Coeff n))} {x : Coeff n}

theorem Done.ends (h : Done rs body s F x t) : Ends (call rs body) s F x t :=
  ⟨h.live, h.pc, h.result.toReturned⟩

/-- All prefix and clock certificates refer to the entry and exit of this guest.
The protected frame is required only at the guest's endpoint. -/
structure CallRun (P : Program) (rs : List Reg) (body : Text) (s : State) (F : ℕ)
    (p : PMF (Coeff n)) (a : State) (B : ℕ) (μ ν : PMF (Exit (Coeff n))) : Prop where
  first : Paid P (pushOps rs) (top F rs) (width rs s.mem) (pushWrites F rs) s a
  saved : Pushed F rs s.mem a.mem
  guest : Stage P a B p (Ends body a (top F rs)) μ
  stage : Stage P s (allowance F rs (width rs s.mem) B (returnWidth μ)) p (Done rs body s F) ν
  trace : ∀ e ∈ ν.support, ∃ z ∈ μ.support, e.value = z.value ∧
    e.ticks = ticks rs + (z.ticks + ticks rs) ∧
    Paid P (popOps rs) (top F rs) (max (width rs s.mem) (returnWidth μ))
      (popWrites rs) z.state e.state ∧ Popped rs s.mem z.state.mem e.state.mem

theorem close_call (ok : Valid rs)
    (pre : Paid P (pushOps rs) (top F rs) (width rs s.mem) (pushWrites F rs) s a)
    (saved : Pushed F rs s.mem a.mem) (guest : Stage P a B p (Ends body a (top F rs)) μ)
    (last : Guest.Placed P (finish body a.pc) (image (popOps rs))) :
    ∃ ν, CallRun P rs body s F p a B μ ν := by
  let w := max (width rs s.mem) (returnWidth μ)
  have tail (z : Exit (Coeff n)) (hz : z ∈ μ.support)
      (g : Ends body a (top F rs) z.value z.state) :
      ∃ t, Paid P (popOps rs) (top F rs) w (popWrites rs) z.state t ∧
        Done rs body s F z.value t ∧ Popped rs s.mem z.state.mem t.mem := by
    have frame := saved.keep g.result.toProtected
    obtain ⟨t, paid, out⟩ := pop_placed_bound ok frame (le_max_left ..)
      ((fits_returns guest.segment z hz).trans (le_max_right ..)) g.live (by rw [g.pc]; exact last)
    refine ⟨t, paid, ⟨paid.live, ?_, out.result ok frame g.result.row⟩, out⟩
    rw [paid.next, g.pc, pre.next, call, wrap_finish]
  obtain ⟨ν, stage, trace⟩ := splice (R := Done rs body s F) pre guest (by
    intro z hz g
    obtain ⟨t, paid, done, _⟩ := tail z hz g
    exact ⟨t, paid, done⟩ : ∀ z ∈ μ.support, Ends body a (top F rs) z.value z.state →
      ∃ t, Paid P (popOps rs) (top F rs) w (popWrites rs) z.state t ∧ Done rs body s F z.value t)
  rw [push_length, pop_length] at stage trace
  refine ⟨ν, pre, saved, guest, stage, ?_⟩
  intro e he
  obtain ⟨z, hz, val, tick, pay⟩ := trace e he
  obtain ⟨t, same, _, out⟩ := tail z hz (guest.post z hz).1
  have eq : e.state = t := (PMF.mem_support_pure_iff ..).mp (by
    rw [← same.run_eq, pay.run_eq, PMF.mem_support_pure_iff])
  exact ⟨z, hz, val, tick, pay, eq.symm ▸ out⟩

theorem call_stage (ok : Valid rs) (entry : Entry F s.mem) (live : s.halted = false)
    (here : At P s.pc (code (call rs body) s.pc))
    (middle : ∀ a : State, Paid P (pushOps rs) (top F rs) (width rs s.mem) (pushWrites F rs) s a →
      Pushed F rs s.mem a.mem → Entry (top F rs) a.mem → At P a.pc (code body a.pc) →
      ∃ μ, Stage P a B p (Ends body a (top F rs)) μ) :
    ∃ a μ ν, CallRun P rs body s F p a B μ ν := by
  obtain ⟨put, site, last⟩ := split_site here
  obtain ⟨a, pre, saved⟩ := push_placed ok entry.high entry.cursor live put
  rw [← pre.next] at site last
  obtain ⟨μ, guest⟩ := middle a pre saved (saved.entry entry.clean) site
  exact ⟨a, μ, close_call ok pre saved guest last⟩

theorem CallRun.guest_again (h : CallRun P rs body s F p a B μ ν) :
    Stage P s (allowance F rs (width rs s.mem) B (returnWidth μ)) p (Ends (call rs body) s F) ν :=
  post_of_stage h.stage (fun _ _ g => g.ends)

/-- Use the actual 225 of each exit for a sharper, pathwise price. -/
theorem CallRun.price (h : CallRun P rs body s F p a B μ ν) (ok : Valid rs)
    (e : Exit (Coeff n)) (he : e ∈ ν.support) :
    ∃ z ∈ μ.support, e.value = z.value ∧ e.ticks = ticks rs + (z.ticks + ticks rs) ∧
      e.state.time = a.time + (z.state.time - a.time) + Clear.blockCharge (popOps rs) z.state.mem ∧
      e.state.time ≤ s.time + allowance F rs (width rs s.mem) B (bits (z.state.mem 225)) ∧
      e.state.mem 217 = z.state.mem 217 ∧ e.state.mem 225 = z.state.mem 225 ∧
      ∀ i, 258 ≤ i → e.state.mem i = z.state.mem i := by
  obtain ⟨z, hz, val, tick, pay, out⟩ := h.trace e he
  obtain ⟨g, time⟩ := h.guest.post z hz
  obtain ⟨t, exactPay, _⟩ := pop_placed ok h.saved g.result g.live pay.site
  have eq : t = e.state := (PMF.mem_support_pure_iff ..).mp (by
    rw [← pay.run_eq, exactPay.run_eq, PMF.mem_support_pure_iff])
  subst t
  refine ⟨z, hz, val, tick, ?_, ?_, out.outputs ok⟩
  · have le := LinkRate.run_time_le (h.guest.segment.physical z hz)
    rw [pay.clock, Nat.add_sub_of_le le]
  · have first := h.first.time
    have last := exactPay.time
    rw [push_length] at first
    rw [pop_length] at last
    unfold allowance
    omega

/-- A guest with the 129 convention may overwrite 257 even at its final instruction. -/
theorem bridge_stage (hi : 265 ≤ H) (base : s.mem 129 = (H : ℤ)) (live : s.halted = false)
    (here : At P s.pc (code (bridge body) s.pc))
    (middle : ∀ a : State, Paid P backup (H+1) (bits (s.mem 257)) (backupWrites H) s a →
      Backed H s.mem a.mem → At P a.pc (code body a.pc) → ∃ μ, Stage P a B p (SwitchEnds body a H) μ) :
    ∃ a μ ν, Paid P backup (H+1) (bits (s.mem 257)) (backupWrites H) s a ∧ Backed H s.mem a.mem ∧
      Stage P a B p (SwitchEnds body a H) μ ∧
      Stage P s (bridgeCost H (bits (s.mem 257)) B) p (Ends (bridge body) s H) ν ∧
      ∀ e ∈ ν.support, ∃ z ∈ μ.support, e.value = z.value ∧ e.ticks = 5 + (z.ticks + 5) ∧
        Paid P recover (H+1) (bits (s.mem 257)) recoverWrites z.state e.state := by
  obtain ⟨put, site, last⟩ := split_site here
  obtain ⟨a, pre, saved⟩ := backup_placed hi base live put
  rw [← pre.next] at site last
  obtain ⟨μ, guest⟩ := middle a pre saved site
  have tail (z : Exit (Coeff n)) (_hz : z ∈ μ.support) (g : SwitchEnds body a H z.value z.state) :
      ∃ t, Paid P recover (H+1) (bits (s.mem 257)) recoverWrites z.state t ∧
        Ends (bridge body) s H z.value t := by
    obtain ⟨t, paid, _, _, _, _, out⟩ :=
      recover_placed saved g.result g.live (by rw [g.pc]; exact last)
    refine ⟨t, paid, paid.live, ?_, out g.row⟩
    rw [paid.next, g.pc, pre.next, bridge, wrap_finish]
  obtain ⟨ν, stage, trace⟩ := splice (R := Ends (bridge body) s H) pre guest tail
  exact ⟨a, μ, ν, pre, saved, guest, stage, trace⟩

#print axioms call
#print axioms bridge
#print axioms call_stage
#print axioms bridge_stage
#print axioms CallRun.price

end CVPRelease.TurnStack
