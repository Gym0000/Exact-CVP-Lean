import ExactCVP.ReleaseOrientSwitchSpill

/-! # A complete execution with a transient spill and two failures -/

namespace CVPRelease.OrientSwitch.Spill

open LinftySVP.Algorithm (Program State WellFormed run bits)
open LinftySVP.Algorithm.Structured (At)
open LinftySVP.Layered.Main
open CVPRelease.Flow (Exit)
open FlagImage (Stage)
open CVP.Parameters (hot)
open OrientFork (Request Caps Raw Replies Delivered pay read)
open OrientFork.Timeout (reply)

variable {m n : ℕ} {r : Request m n} {P : Program} {s z : State}

/-- Only the width of one borrowed word is needed besides address costs.
The two pointer computations and descriptor stores are priced separately. -/
def budget (r : Request m n) (s : State) : Caps :=
  let L := foldPC linked s.pc
  ⟨(area r.F (bits (s.mem 265))).unit L * 14 + (OrientFork.Timeout.area r.F).unit L * 7,
    0, r.F+4⟩

theorem actual (d : DenseEntry r linked P s z) (big : Meter.limit r.c n < r.u+r.v)
    (Z : Program) (T : ℕ → ℕ) :
    ∃ x v, run P 10 z = PMF.pure x ∧ Borrowed z.mem x.mem ∧
      run P 21 z = PMF.pure v ∧ Delivered r 0 (reply r) v.mem ∧
      v.mem 139 = (r.F : ℤ) ∧ v.mem 257 = -1 ∧ v.mem 264 = -1 ∧
      DenseStage r linked (budget r s) Z T P s z (PMF.pure ⟨(none,none), v, 21⟩) := by
  have hi := d.high.free d.raw
  have bound : bits (z.mem 265) ≤ bits (s.mem 265) := by
    by_cases inRange : 265 < r.F
    · rw [d.kept.high _ le_rfl inRange]
    · rw [d.clean 265 (le_of_not_gt inRange)]
      exact Nat.zero_le _
  obtain ⟨x, y, pre, bad, path, restored, here, dest⟩ :=
    borrowed_run d bound
  have input := restored.kept.raw d.raw d.high
  have tail : Guest.Clean (r.F+4) y.mem :=
    fun i ge => (restored.above i (by omega)).trans (d.clean i (by omega))
  obtain ⟨_, write, ok⟩ := OrientFork.Timeout.slot_exact input tail
  obtain ⟨v, paid, pc, packet⟩ := pay (post := Delivered r 0 (reply r)) write ok
    path.live here dest.le
  have kept := restored.kept.trans
    (Frame.of_keep (OrientFork.Timeout.frame (r := r) input.layout.high paid.frame))
  have span : run P 21 z = PMF.pure v := by
    rw [show 21 = 14+7 by rfl, LinftySVP.Algorithm.run_add, path.span.run, PMF.pure_bind,
      paid.span.run]
  have protect (i : ℕ) (h : i = 139 ∨ i = 257 ∨ i = 264) : v.mem i = y.mem i := by
    apply paid.frame
    simp only [OrientFork.Timeout.cells, Finset.mem_union, OrientFork.mem_low,
      Finset.mem_insert, Finset.mem_singleton]
    omega
  refine ⟨x, v, pre.span.run, bad, span, packet,
    (protect 139 (by decide)).trans (restored.free.trans d.raw.regs.free),
    (protect 257 (by decide)).trans restored.first,
    (protect 264 (by decide)).trans restored.last, ?_, ?_, ?_⟩
  · have seg := (Flow.at_entry P v ((none,none) : Replies n)).prepend span
    rw [PMF.pure_map, Nat.add_zero] at seg
    exact seg.weaken (Nat.add_le_add (path.ticks le_rfl) (paid.ticks le_rfl))
  · rw [OrientFork.Timeout.orders big, PMF.pure_map]
  · intro e he
    obtain rfl := (PMF.mem_support_pure_iff ..).mp he
    exact ⟨⟨paid.live, pc.trans dest, d.kept.trans kept, reply r, rfl, le_rfl, packet⟩,
      ((path.charge le_rfl).join (paid.charge le_rfl)).time⟩

/-- The slot certificate can be supplied unconditionally on compulsory
timeout. The test, both spills, the branch over the halt, all descriptor
stores, the comparison and the return transfer are included in the run. -/
theorem closed (a : Raw r s.mem) (hi : High r) (clean : Guest.Clean r.F s.mem)
    (live : s.halted = false)
    (put : At P s.pc (program linked s.pc))
    (large : r.cutoff < r.count) (big : Meter.limit r.c n < r.u+r.v)
    (Z : Program) (T : ℕ → ℕ) :
    let L := exitPC linked s.pc
    let ticks := 5*(n-hot r.c n)+79
    ∃ z x y, Call r linked 0 L (budget r s) Z T P s z (PMF.pure ⟨0, y, ticks⟩) ∧
      run P (r.frontTicks+1+10) s = PMF.pure x ∧
      x.mem 129 = -1 ∧ x.mem 265 = -1 ∧ ¬Frame r.F s.mem x.mem ∧
      run P ticks s = PMF.pure y ∧ y.pc = L ∧ y.halted = false ∧
      y.mem 139 = (r.F : ℤ) ∧ y.mem 257 = -1 ∧ y.mem 264 = -1 ∧
      y.mem 216 = 0 ∧ y.mem 217 = ((r.F+4 : ℕ) : ℤ) ∧
      y.mem 225 = ((r.F+4+n : ℕ) : ℤ) ∧ read n y.mem = 0 ∧
      Guest.Clean (r.F+4+n) y.mem ∧ Frame r.F s.mem y.mem := by
  intro L ticks
  have ng : ¬r.Small := not_le.mpr large
  obtain ⟨z, h, entry⟩ := dense_handoff a hi clean live put large
  obtain ⟨x, v, spill, bad, done, packet, free, first, last, d⟩ := actual entry big Z T
  obtain ⟨g, links, stage⟩ := dense_call a hi h large d
  let e : Exit (Replies n) := ⟨(none, none), v, 21⟩
  obtain ⟨p, eq, _, given, ret, num, sol⟩ := (links e ((PMF.mem_support_pure_iff ..).mpr rfl)).packet
  have pEq := OrientFork.Timeout.packet_eq eq packet given
  subst p
  let y := (g e).state
  have count : (g e).ticks = 21+36 := num
  have time : r.frontTicks+1+(g e).ticks = ticks := by
    rw [count, Request.frontTicks, OrientTest.exactTicks,
      ite_eq_right (show ¬ r.u*r.v ≤ OrientTest.threshold r.c n from ng), OrientTest.exponent]
    unfold ticks
    omega
  have reached : run P (r.frontTicks+1+10) s = PMF.pure x := by
    rw [LinftySVP.Algorithm.run_add, h.paid.span.run, PMF.pure_bind, spill]
  have broken : ¬Frame r.F s.mem x.mem := by
    intro f
    have invalid := (f.regs 129 (by decide) (by decide)).trans a.regs.free
    rw [bad.lost] at invalid
    omega
  have seen : run P ticks s = PMF.pure y := by
    rw [← time, LinftySVP.Algorithm.run_add, h.paid.span.run, PMF.pure_bind,
      count, LinftySVP.Algorithm.run_add, done, PMF.pure_bind]
    exact ret.paid.span.run
  have joint : Call r linked 0 L (budget r s) Z T P s z (PMF.pure ⟨0, y, ticks⟩) := by
    have out : Exit.after (r.frontTicks+1) (g e) = ⟨0, y, ticks⟩ := by
      change Exit.mk (g e).value (g e).state (r.frontTicks+1+(g e).ticks) = _
      rw [time, sol]
      rfl
    refine ⟨h, ?_, fun small => (ng small).elim, fun _ => ⟨entry, _, d, g, links, ?_⟩⟩
    · rw [PMF.pure_map, PMF.pure_map] at stage
      rw [Request.cost, ite_eq_right ng]
      exact out ▸ stage
    · rw [PMF.pure_map, PMF.pure_map]
      exact congrArg PMF.pure out.symm
  have data := (joint.stage.post _ ((PMF.mem_support_pure_iff ..).mpr rfl)).1
  obtain ⟨zero, addr, val, _⟩ := ret.out.both_missing rfl rfl
  have top : y.mem 225 = ((r.F+4+n : ℕ) : ℤ) := ret.out.tail
  have tail : Guest.Clean (y.mem 225).toNat y.mem := ret.out.result.endpoints.2.2.2.2.2.2
  rw [top, Int.toNat_natCast] at tail
  exact ⟨z, x, y, joint, reached, bad.lost, bad.high, broken, seen, ret.next, ret.paid.live,
    (ret.paid.frame 139 (by rw [OrientFork.mem_low]; omega)).trans free, (ret.paid.frame 257 (by rw [OrientFork.mem_low]; omega)).trans first,
    (ret.paid.frame 264 (by rw [OrientFork.mem_low]; omega)).trans last, zero, addr, top, val, tail, data.kept⟩

#print axioms actual
#print axioms closed

end CVPRelease.OrientSwitch.Spill
