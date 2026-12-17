import ExactCVP.ReleaseRouteBatchSegment

/-! # Resource bounds through the realized peel breakpoint

The caller may continue immediately on a short branch. Bounds for a
branch therefore extend to its own return, with no extra padding.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, State → CPU, Program → Image,
  run → execute, bits → mag, addressBits → addrBits

namespace CVPRelease.RouteBatch
open CVP CVP.BinaryFiber CVP.IntegerAveraging CVP.PairStream
open Edge (ExactRun)

variable {a : Batch} {P : Image} {s z : CPU} {out final : a.Tape → CPU}
  {duration : a.Tape → ℕ} {i : ℕ}

namespace Online
variable (r : Online P s a out final duration)
include r

/-- The last deterministic call has a Runs proof in the window computed
from its input, with the same final memory and its actual write prefix. -/
theorem peel_runs (t : a.Tape) :
    Runs (PeelRAM.capacity (a.source t) a.B) PeelRAM.program (out t).mem
        (PeelRAM.tickBound (a.source t) a.B) (PeelRAM.arena (a.source t) a.B)
        (fun v => v = (final t).mem ∧ PeelRAM.Output (a.source t) a.B v) ∧
    PrefixIn PeelRAM.program (out t).mem (duration t) (PeelRAM.arena (a.source t) a.B) ∧
    SameOutside (PeelRAM.arena (a.source t) a.B) (out t).mem (final t).mem :=
  PeelRAM.same_capacity_run (r.peel t).path (r.handoff t).valid (r.handoff t).high

/-- Every prefix of the actual continuation is a reachable state of the
original program. Resource bounds use the caller's initial counters.
In particular no second initial-space allowance is added for the peel. -/
theorem peel_prefix (t : a.Tape) (hi : i ≤ duration t)
    (hz : z ∈ (execute P i (out t)).support) :
    z ∈ (execute P (ticks a+i) s).support ∧
    final t ∈ (execute P (duration t-i) z).support ∧ z.halted = false ∧
    SameOutside (writes a ∪ PeelRAM.writes (a.source t) a.B) s.mem z.mem ∧
    (∀ q, 256 < q → q < a.p → z.mem q = s.mem q) ∧
    z.time ≤ s.time + a.onlineTime P.length s.pc ∧
    z.peak ≤ TapeRAM.baseline s + 2*a.onlineTime P.length s.pc ∧
    LinftySVP.Algorithm.space z.mem ≤ TapeRAM.baseline s + 2*a.onlineTime P.length s.pc := by
  have here : z ∈ (execute P (ticks a+i) s).support := by
    rw [r.toPhysical.resume]
    exact (PMF.mem_support_bind_iff ..).mpr ⟨t,TapeRAM.tapeLaw_mem t,hz⟩
  have rest : final t ∈ (execute P (duration t-i) z).support := by
    obtain ⟨v,hv⟩ := (execute P (duration t-i) z).support_nonempty
    have mem : v ∈ (execute P (duration t) (out t)).support := by
      rw [← Nat.add_sub_of_le hi,LinftySVP.Algorithm.run_add]
      exact (PMF.mem_support_bind_iff ..).mpr ⟨z,hz,hv⟩
    rw [(r.peel t).path.returned.span.run] at mem
    exact (PMF.mem_support_pure_iff ..).mp mem ▸ hv
  have tm := (FasterSVP.RAM.run_mono _ _ _ _ rest).1.trans (r.time_le t)
  have growth := TapeRAM.run_growth here
  have bound : TapeRAM.baseline z ≤ TapeRAM.baseline s + 2*a.onlineTime P.length s.pc := by
    omega
  refine ⟨here,rest,?_,?_,?_,tm,(le_max_left ..).trans bound,(le_max_right ..).trans bound⟩
  · by_contra bad
    rw [run_halted _ _ _ (Bool.eq_true_of_not_eq_false bad)] at rest
    exact bad (((PMF.mem_support_pure_iff ..).mp rest) ▸ (r.peel t).path.returned.live)
  · exact ((r.toPhysical.frame t).mono Finset.subset_union_left).trans
      (((r.peel t).path.saved i hi z hz).mono Finset.subset_union_right)
  · intro q high old
    have top : a.p ≤ a.free := by unfold Batch.free Batch.marks Batch.paths; omega
    exact (r.peel_frame t hi hz high (old.trans_le top)).trans
      (high_frame (r.toPhysical.frame t) high (.inl old))

end Online

#print axioms Online.peel_runs
#print axioms Online.peel_prefix

end CVPRelease.RouteBatch
