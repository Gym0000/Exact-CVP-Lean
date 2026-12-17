import ExactCVP.ReleaseFinishRatePath

/-! # Text contracts and global prefix guarantees for the linked image -/
namespace CVPRelease.FinishRate

open LinftySVP.Algorithm (Program State run space WellFormed)
open LinftySVP.Algorithm.Structured (SameOutside)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Layered (block)
open RSA.RAM.Lib (PrefixIn)
open RSA.RAM.Lib.Compose (Runs writePrefix_append writePrefix_mono)
open ScoreRAM (clearedX clearedV)

variable {c : Call} {s v w y l u z : State} {H : Program} {k j : ℕ}

def ticks (c : Call) (k j : ℕ) :=
  CorrSpace.ticks c.m c.n c.K + (2 + ((CorrPass.prepTicks c.n+k) + j))

noncomputable abbrev Call.lastWrites (c : Call) :=
  CleanSetup.writes c.desc c.A c.t (clearedX c.A c.t) (clearedV c.A c.t) c.survivors

/-- Union of the actual phase write sets. No interval covering the
three full sparse dictionaries is needed. -/
noncomputable def footprint (c : Call) :=
  CorrSpace.writes c.p c.m c.n c.K c.R ∪ ({20,135} ∪
    (CorrPass.footprint c.cfg (c.K+1) c.n c.p.free (c.survivors.length*c.n) ∪ c.lastWrites))

namespace Path

variable (h : Path c H s v w y l u z k j)
include h

/-- Contracts for the four fixed Text fragments. Between prepText and
CleanSetup.text the original 173-instruction CorrBatch loop runs from l
to u, with its own placed trace of linked calls and branches. -/
theorem library :
    Runs (CorrSpace.window c.p c.A c.t c.us c.R) CorrSpace.spaceText s.mem
      (CorrSpace.ticks c.m c.n c.K) (CorrSpace.writes c.p c.m c.n c.K c.R)
      (CorrSpace.Result c.p c.A c.t c.us c.raw) ∧
    Runs (ScheduleRAM.window c.stop.size) (block CorrectionLoop.save) v.mem 2 {20,135}
      (fun a => a = w.mem) ∧
    Runs (CorrPass.prepWindow c.cfg c.m c.R) CorrPass.prepText w.mem (CorrPass.prepTicks c.n)
      (CorrPass.prepWrites c.cfg (c.K+1) c.n) (fun a => a = l.mem) ∧
    run H k l = PMF.pure u ∧
    Runs (CleanSetup.arena c.desc c.survivors.length c.m c.n u.mem) CleanSetup.text u.mem
      (CleanSetup.ticks c.desc c.survivors.length c.m c.n) c.lastWrites
      (fun a => a = z.mem ∧ CleanSetup.Output c.desc c.survivors.length
        (CleanSetup.answer c.desc c.A c.t c.survivors) a) :=
  ⟨CorrSpace.space_run h.entry, h.save.library, h.pass.front.path.runs rfl,
    h.pass.batch.law, h.clean.runs⟩

theorem prefixes :
    PrefixIn CorrSpace.spaceText s.mem (CorrSpace.ticks c.m c.n c.K)
      (CorrSpace.writes c.p c.m c.n c.K c.R) ∧
    PrefixIn (block CorrectionLoop.save) v.mem 2 {20,135} ∧
    PrefixIn CorrPass.prepText w.mem (CorrPass.prepTicks c.n)
      (CorrPass.prepWrites c.cfg (c.K+1) c.n) ∧
    PrefixIn CleanSetup.text u.mem j c.lastWrites :=
  ⟨h.alloc.localWrites, h.save.written, h.pass.prepPrefix, h.clean.phase.path.prefixIn⟩

theorem law : run H (ticks c k j) s = PMF.pure z :=
  (Input.continue_run h.alloc.law _).trans ((h.save.resume _).trans
    ((Input.continue_run h.pass.law j).trans h.clean.phase.path.path))

theorem supported : z ∈ (run H (ticks c k j) s).support := by rw [h.law]; simp

theorem pc : z.pc = s.pc+683 := by
  have av : v.pc = s.pc+66 := h.alloc.pc
  have az : z.pc = u.pc+381 := h.clean.phase.path.pc
  rw [az,h.pass.pc,h.save.next,av]

theorem writes : WritePrefix H s (ticks c k j) (footprint c) := by
  apply writePrefix_append h.alloc.law
    (writePrefix_mono h.alloc.writes Finset.subset_union_left)
  apply writePrefix_append h.save.run_eq (writePrefix_mono h.save.prefix_writes
    (Finset.subset_union_left.trans Finset.subset_union_right))
  exact writePrefix_append h.pass.law
    (writePrefix_mono h.pass.writes (Finset.subset_union_left.trans
      (Finset.subset_union_right.trans Finset.subset_union_right)))
    (writePrefix_mono h.clean.phase.path.writes (Finset.subset_union_right.trans
      (Finset.subset_union_right.trans Finset.subset_union_right)))

theorem frame : SameOutside (footprint c) s.mem z.mem :=
  h.writes.frame _ le_rfl z h.supported

theorem zone {i : ℕ} (hi : 256 < i) (mem : i ∈ footprint c) :
    c.p.free ≤ i ∧ i < c.endAt := by
  have order := c.p.order c.m c.n c.K c.R
  have up : c.stop ≤ c.endAt := by
    unfold Call.endAt
    rw [CleanSetup.nextFree_eq]
    exact ((Nat.le_add_right ..).trans (Nat.le_add_right ..)).trans (Nat.le_add_right ..)
  have short : c.survivors.length ≤ c.R := List.length_filterMap_le ..
  have used : c.p.free + c.survivors.length*c.n ≤ c.p.base c.n c.R :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ short) _
  unfold Call.stop at up
  simp only [footprint, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    CorrSpace.mem_writes, CorrPass.mem_footprint, Call.cfg, CorrSpace.Plan.cp_eq,
    CorrSpace.Plan.up_eq] at mem
  rcases mem with h₁ | h₂ | h₃ | h₄
  · omega
  · omega
  · simp only [CorrSpace.Plan.config] at h₃
    omega
  · obtain ⟨lo,lt⟩ := h.clean.zone hi h₄
    change c.p.stop c.m c.n c.K c.R ≤ i at lo
    exact ⟨by omega,lt⟩

theorem time : z.time ≤ s.time + c.price := by
  have av : v.pc = s.pc+66 := h.alloc.pc
  have aw : w.pc = s.pc+68 := by rw [h.save.next,av]
  have au : u.pc = s.pc+302 := by rw [h.pass.pc,aw]
  have short : c.survivors.length ≤ c.raw.length := List.length_filterMap_le ..
  have last := h.clean.charge.trans (Nat.add_le_add_left
    (ListReturn.time_mono c.desc _ _ _ short (ListReturn.measured h.clean.input)) _)
  have first := CorrSpace.wire_time h.alloc
  have second : w.time ≤ v.time + (ScheduleRAM.budget 2 c.stop.size).time := h.save.paid
  have third := h.pass.paid
  rw [aw] at third
  rw [au] at last
  unfold Call.price ListReturn.price CorrectionLoop.price
  rw [h.site, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc]
  exact last.trans (Nat.add_le_add_right (third.trans (Nat.add_le_add_right
    (second.trans (Nat.add_le_add_right first _)) _)) _)

theorem duration : ticks c k j ≤ c.price :=
  Nat.le_of_add_le_add_left
    ((PublicCopy.live_ticks h.supported h.clean.phase.path.live).trans h.time)

theorem peak (live : s.halted = false) (here : Guest.Placed H s.pc (ListReturn.program s.pc)) :
    WellFormed z ∧ z.peak ≤ max s.peak (space s.mem) + 2*(z.time-s.time) := by
  have fetch : H[s.pc]? = some (.const 8 0) := here 0 (by rw [ListReturn.length]; decide)
  exact Correction.peak_of_first h.law (by unfold ticks; omega) live fetch (by simp) (by simp)

/-- Frame, time and peak at every intermediate observation. -/
theorem during {i : ℕ} {a : State} (hi : i ≤ ticks c k j) (ha : a ∈ (run H i s).support) :
    a.halted = false ∧ s.time ≤ a.time ∧ a.time ≤ s.time + c.price ∧
    a.peak ≤ z.peak ∧ SameOutside (footprint c) s.mem a.mem ∧
    ∀ t, 256 < t → (t < c.p.free ∨ c.endAt ≤ t) → a.mem t = s.mem t := by
  obtain ⟨z',hz,rest⟩ := LinftySVP.Algorithm.run_support_extend H s a hi ha
  rw [h.law, PMF.mem_support_pure_iff] at hz
  subst z'
  obtain ⟨clock,peak⟩ := FasterSVP.RAM.run_mono H _ a z rest
  have same := h.writes.frame i hi a ha
  refine ⟨?_,(FasterSVP.RAM.run_mono H _ s a ha).1, clock.trans h.time, peak, same, ?_⟩
  · cases halt : a.halted with
    | false => rfl
    | true =>
      rw [LinftySVP.Algorithm.run_halted H _ _ halt, PMF.mem_support_pure_iff] at rest
      have := h.clean.phase.path.live
      rw [rest,halt] at this
      contradiction
  · intro t ht away
    apply same
    intro mem
    have := h.zone ht mem
    omega

end Path

#print axioms ticks
#print axioms Path.library
#print axioms Path.prefixes
#print axioms Path.law
#print axioms Path.time
#print axioms Path.writes
#print axioms Path.zone
#print axioms Path.peak
#print axioms Path.during

end CVPRelease.FinishRate
