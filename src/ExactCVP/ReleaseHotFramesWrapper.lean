import ExactCVP.ReleaseHotFramesRuns

/-! # A placed wrapper around a variable-duration LIST stage -/
namespace CVPRelease.HotFrames

open LinftySVP.Algorithm (Program State Memory run bits addressBits)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open TurnStack
open Spill (Reg Checked)
open Spec (Coeff)
open FlagImage (Stage)
open CVPRelease.Flow (Exit)
open scoped RSA.Machine.Primitives

/-- One fixed image on either side of the guest. -/
def fee (d : Frame) (H w B : ℕ) :=
  cost H w d.enter.length + (B + cost H w d.leave.length)

structure EndAt {n : ℕ} (d : Frame) (slot : Slot) (s : State) (F H k : ℕ)
    (xs : Rows n) (t : State) : Prop where
  live : t.halted = false
  pc : t.pc = d.nextPC slot s.pc
  back : Back d F H k s.mem xs t.mem

/-- All four boundaries are physical. The inner segment can temporarily
overwrite the link, the saved frame, and the whole low bank. -/
structure Call {n : ℕ} (d : Frame) (slot : Slot) (P : Program) (s : State)
    (F H k w B : ℕ) (p : PMF (Rows n)) (a : State)
    (μ ν : PMF (Exit (Rows n))) : Prop where
  pre : Paid P d.enter H w (d.putWrites F) s a
  start : Start d F s.mem a.mem
  site : Guest.Placed P a.pc (slot a.pc)
  inner : Stage P a B p (Return slot a (d.limit F) H k) μ
  stage : Stage P s (fee d H w B) p (EndAt d slot s F H k) ν
  trace : ∀ e ∈ ν.support, ∃ z ∈ μ.support, e.value = z.value ∧
    e.ticks = d.enter.length + (z.ticks + d.leave.length) ∧
    Paid P d.leave H w d.takeWrites z.state e.state ∧
    e.state.mem 41 = z.state.mem 41 ∧ e.state.mem 218 = z.state.mem 218 ∧
    e.state.mem 248 = z.state.mem 248 ∧ ∀ i, 258 ≤ i → e.state.mem i = z.state.mem i

variable {d : Frame} {slot : Slot} {P : Program} {s a : State} {F H k w B n : ℕ}
    {p : PMF (Rows n)} {μ ν : PMF (Exit (Rows n))}

/-- A slot is required only on the entry state produced by this specific
push. It may have an arbitrary instruction count and stopping distribution. -/
theorem wrapper_stage (ok : d.Legal) (h : Entry F s.mem)
    (room : d.limit F ≤ H) (fit : Fits d w s.mem) (wide : addressBits H ≤ w)
    (live : s.halted = false) (here : Guest.Placed P s.pc (d.wrapper slot s.pc))
    (body : ∀ a : State, Paid P d.enter H w (d.putWrites F) s a →
      Start d F s.mem a.mem → Guest.Placed P a.pc (slot a.pc) →
      ∃ μ, Stage P a B p (Return slot a (d.limit F) H k) μ) :
    ∃ a μ ν, Call d slot P s F H k w B p a μ ν := by
  obtain ⟨put, site, last⟩ := Frame.sites here
  obtain ⟨a, pre, start⟩ := enter_placed ok h room fit live put
  have loc : a.pc = d.startPC s.pc := pre.next
  unfold Frame.stopPC at last
  rw [← loc] at site last
  obtain ⟨μ, inner⟩ := body a pre start site
  have tail (z : Exit (Rows n)) (r : Return slot a (d.limit F) H k z.value z.state) :
      ∃ t, Paid P d.leave H w d.takeWrites z.state t ∧ EndAt d slot s F H k z.value t ∧
        t.mem 41 = z.state.mem 41 ∧ t.mem 218 = z.state.mem 218 ∧
        t.mem 248 = z.state.mem 248 ∧ ∀ i, 258 ≤ i → t.mem i = z.state.mem i := by
    obtain ⟨t, paid, back, same⟩ := leave_placed ok start fit wide r.kept r.array r.live
      (P := P) (by rw [r.pc]; exact last)
    refine ⟨t, paid, ⟨paid.live, ?_, back⟩, same⟩
    rw [paid.next, r.pc, loc]
    rfl
  have resume (z : Exit (Rows n)) (_hz : z ∈ μ.support)
      (r : Return slot a (d.limit F) H k z.value z.state) :
      ∃ t, Paid P d.leave H w d.takeWrites z.state t ∧ EndAt d slot s F H k z.value t := by
    obtain ⟨t, paid, out, _⟩ := tail z r
    exact ⟨t, paid, out⟩
  obtain ⟨ν, stage, trace⟩ := splice (R := EndAt d slot s F H k) pre inner resume
  refine ⟨a, μ, ν, pre, start, site, inner, stage, ?_⟩
  intro e he
  obtain ⟨z, hz, eq, ticks, paid⟩ := trace e he
  obtain ⟨t, r, _, same⟩ := tail z (inner.post z hz).1
  have un : t = e.state := (PMF.mem_support_pure_iff ..).mp (by
    rw [← paid.run_eq, r.run_eq, PMF.mem_support_pure_iff])
  subst t
  exact ⟨z, hz, eq, ticks, paid, same⟩

/-- Exact operand-dependent charges as well as a bound using the elapsed
time of the actual LIST execution instead of its worst case. -/
theorem Call.account (h : Call d slot P s F H k w B p a μ ν)
    (e : Exit (Rows n)) (he : e ∈ ν.support) :
    ∃ z ∈ μ.support, e.value = z.value ∧
      e.ticks = d.enter.length + (z.ticks + d.leave.length) ∧
      Paid P d.leave H w d.takeWrites z.state e.state ∧
      e.state.time = s.time + Clear.blockCharge d.enter s.mem + (z.state.time - a.time) +
        Clear.blockCharge d.leave z.state.mem ∧
      e.state.time ≤ s.time + fee d H w (z.state.time - a.time) := by
  obtain ⟨z, hz, val, tick, pay, _⟩ := h.trace e he
  have le := LinkRate.run_time_le (h.inner.segment.physical z hz)
  refine ⟨z, hz, val, tick, pay, ?_, ?_⟩
  · rw [← h.pre.clock, Nat.add_sub_of_le le, pay.clock]
  · have := h.pre.time
    have := pay.time
    unfold fee
    omega

#print axioms fee
#print axioms wrapper_stage
#print axioms Call.account

end CVPRelease.HotFrames
