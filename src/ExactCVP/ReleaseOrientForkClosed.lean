import ExactCVP.ReleaseOrientForkTimeout

/-! # An unconditional execution of the full image on a class of dense inputs -/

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

namespace Timeout

/-- The returned packet in this instance is uniquely determined by its
two missing values and the two physically computed addresses. -/
theorem packet_eq {p : Packet n} {v : Memory} (answers : p.values = (none, none))
    (a : Delivered r 0 (reply r) v) (b : Delivered r 0 p v) : p = reply r := by
  have d : p.desc = r.F := Int.ofNat_inj.mp (b.desc.symm.trans a.desc)
  have t : p.top = r.F+4 := Int.ofNat_inj.mp (b.top.symm.trans a.top)
  cases p with
  | mk x y u v =>
    simp only [Packet.values, ScoreFold.value, Prod.mk.injEq, Option.map_eq_none_iff] at answers
    obtain ⟨rfl,rfl⟩ := answers
    simp only at d t
    subst u v
    rfl

/-- Seven instructions in the supplied slot, 34 in the comparison and
two in its return transfer. The descriptor payloads need no initialization.
There is no incoming bound on the input coordinate sizes. -/
theorem closed (a : Raw r s.mem) (big : Meter.limit r.c n < r.u+r.v)
    (large : r.cutoff < r.count) (tail : Guest.Clean (r.F+4) s.mem)
    (live : s.halted = false) (put : At P s.pc (code slot s.pc))
    (limit : exitPC slot s.pc ≤ L) (Z : Program) (T : ℕ → ℕ) :
    let ticks := 5*(n-hot r.c n)+65
    ∃ y, Call r slot 0 L (budget r s.pc) Z T P s (PMF.pure ⟨0, y, ticks⟩) ∧
      run P ticks s = PMF.pure y ∧ y.pc = exitPC slot s.pc ∧ y.halted = false ∧
      y.mem 216 = 0 ∧ y.mem 217 = ((r.F+4 : ℕ) : ℤ) ∧
      y.mem 225 = ((r.F+4+n : ℕ) : ℤ) ∧ read n y.mem = 0 ∧
      Guest.Clean (r.F+4+n) y.mem ∧ Raw r y.mem ∧ Keep r.F s.mem y.mem := by
  intro ticks
  have ng : ¬ r.Small := not_le.mpr large
  obtain ⟨z, route⟩ := route a 0 live put limit
  have hi := a.layout.high
  have clean : Guest.Clean (r.F+4) z.mem := clean_low route.paid.frame (by omega) tail
  obtain ⟨x, body, xdesc, dense⟩ := actual big (route.entry ng) clean Z T
  obtain ⟨g, links, call⟩ := dense_call route ng dense
  let e : Exit (Replies n) := ⟨(none, none), x, 7⟩
  obtain ⟨p, eq, _, given, ret, count, solution⟩ := (links e ((PMF.mem_support_pure_iff ..).mpr rfl)).packet
  have pEq := packet_eq eq xdesc given
  subst p
  let y := (g e).state
  have num : (g e).ticks = 7+36 := count
  have time : r.frontTicks+1 + (g e).ticks = ticks := by
    rw [num, Request.frontTicks, OrientTest.exactTicks,
      ite_eq_right (show ¬ r.u*r.v ≤ OrientTest.threshold r.c n from ng), OrientTest.exponent]
    unfold ticks
    omega
  have seen : run P ticks s = PMF.pure y := by
    rw [← time, LinftySVP.Algorithm.run_add, route.paid.span.run, PMF.pure_bind,
      num, LinftySVP.Algorithm.run_add, body.span.run, PMF.pure_bind]
    exact ret.paid.span.run
  have joint : Call r slot 0 L (budget r s.pc) Z T P s (PMF.pure ⟨0, y, ticks⟩) := by
    rw [PMF.pure_map, PMF.pure_map] at call
    have eout : Exit.after (r.frontTicks+1) (g e) = ⟨0, y, ticks⟩ := by
      change Exit.mk (g e).value (g e).state (r.frontTicks+1 + (g e).ticks) = _
      rw [time, solution]
      rfl
    exact eout ▸ call
  have data := (joint.stage.post _ ((PMF.mem_support_pure_iff ..).mpr rfl)).1
  obtain ⟨zero, addr, val, _⟩ := ret.out.both_missing rfl rfl
  have last : y.mem 225 = ((r.F+4+n : ℕ) : ℤ) := ret.out.tail
  have cleanEnd : Guest.Clean (r.F+4+n) y.mem := by
    obtain ⟨_, H, _, ptr, _, _, _, _, ok⟩ := ret.out.result.pointer
    have eqH : H = r.F+4+n := Int.ofNat_inj.mp (ptr.symm.trans last)
    exact eqH ▸ ok
  exact ⟨y, joint, seen, ret.next, ret.paid.live, zero, addr, last, val,
    cleanEnd, data.raw, data.kept⟩

#print axioms packet_eq
#print axioms closed
end Timeout

end CVPRelease.OrientFork

