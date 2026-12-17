import ExactCVP.ReleaseDenseFeedRoute
import ExactCVP.ReleaseDenseFeedPrice

/-! # Returning across the complete draw, gate, and group entry -/

namespace CVPRelease.DenseFeed
open LinftySVP.Algorithm (State Memory Program WellFormed)
open GroupGate (Data)
open FlagImage (Stage)
open CVPRelease.Flow (Exit)
open Edge (RowAt)

variable {m n endPC : ℕ} {d : Source m n} {o : Side} {D : Data m n}
  {P : Program} {s t z : State} {a : D.Draw}

/-- The actual frontier published in 173, including the reserve on rejection. -/
def next (D : Data m n) (a : D.Draw) :=
  if D.Pass a then (D.plan a).next else GroupAbort.stop D

theorem past (D : Data m n) (a : D.Draw) : D.p ≤ next D a := by
  have h := GroupGate.after_ids D a
  have le : D.p ≤ D.next a := D.past.le.trans ((Nat.le_add_right ..).trans h)
  unfold next
  split
  next ok => rwa [Data.next, ite_eq_left ok] at le
  next bad => exact le.trans (GroupAbort.covers bad)

namespace Routed
variable (r : Routed D P t endPC a z)
include r

theorem high (i : ℕ) (hi : 256 < i) (loc : i < D.p ∨ next D a ≤ i) : z.mem i = t.mem i := by
  rcases r.route with e | e
  · rw [next, ite_eq_left e.ok] at loc
    exact e.high i hi loc
  · rw [next, ite_eq_right e.bad] at loc
    exact e.high i hi loc

theorem ports (h : GroupGate.Input D t.mem) : GroupGate.Input D z.mem := by
  have saved (i : ℕ) (lo : 100 ≤ i) (hi : i ≤ 131) := r.held i (.inl ⟨lo, hi⟩)
  refine ⟨h.layout, h.resident.keep h.layout (fun i lo hi => saved i (by omega) hi)
    (fun i hi lt => r.high i hi (.inl lt)), ?_⟩
  constructor <;> rw [saved _ (by decide) (by decide)]
  exacts [h.worker.count, h.worker.rank, h.worker.quota, h.worker.rows, h.worker.base]

theorem tape (l : GroupGate.Layout D) : TapeRAM.Resident z.mem D.p (BucketDraw.encode a) := by
  have last : ∃ v k, GroupGate.Outcome D P t a v k ∧ ∀ i, 199 < i → z.mem i = v.mem i := by
    rcases r.route with e | e
    · exact e.history
    · obtain ⟨v, k, out, reset⟩ := e.history
      exact ⟨v, k, out, reset.frame⟩
  obtain ⟨v, k, out, frame⟩ := last
  have := l.high
  exact fun i => (frame _ (by omega)).trans (out.frame.tape i)

theorem control :
    z.halted = false ∧ z.pc = (if D.Pass a then t.pc+806 else endPC) ∧
    z.mem 173 = (next D a : ℤ) ∧ z.mem 183 = 0 ∧ z.mem 184 = 0 ∧ z.mem 185 = 0 := by
  rcases r.route with e | e
  · rw [next, ite_eq_left e.ok, ite_eq_left e.ok]
    exact ⟨e.live, e.pc, e.start.bank.free, e.start.flag, e.start.row, e.start.score⟩
  · obtain ⟨_, _, _, reset⟩ := e.history
    rw [next, ite_eq_right e.bad, ite_eq_right e.bad]
    exact ⟨e.live, reset.pc, reset.free, reset.miss, reset.row, reset.key⟩

end Routed

/-- The postcondition at either actual branch destination. The high frame
includes the entire borrowed zero row and all old inputs. -/
structure Arrived (d : Source m n) (o : Side) (P : Program) (s t : State)
    (endPC : ℕ) (a : (d.gate o).Draw) (z : State) : Prop where
  routed : Routed (d.gate o) P t endPC a z
  live : z.halted = false
  well : WellFormed z
  pc : z.pc = if (d.gate o).Pass a then s.pc+872 else endPC
  free : z.mem 173 = (next (d.gate o) a : ℤ)
  high : ∀ i, 265 ≤ i → (i < d.F+m ∨ next (d.gate o) a ≤ i) → z.mem i = s.mem i
  clean : Guest.Clean (next (d.gate o) a) z.mem
  anchor : z.mem 190 = s.mem 190
  target : z.mem 182 = (d.target : ℤ)
  cleared : Cleared z.mem
  arrays : Arrays d z.mem
  zero : RowAt z.mem d.F (0 : Fin m → ℤ)
  input : GroupGate.Input (d.gate o) z.mem
  tape : TapeRAM.Resident z.mem (d.F+m) (BucketDraw.encode a)

theorem arrive {b : (d.gate o).Draw} (h : Input d s.mem) (f : SetupRun d o P s t)
    (r : Routed (d.gate o) P t endPC b z) (wf : WellFormed z) :
    Arrived d o P s t endPC b z := by
  have old (i : ℕ) (hi : 265 ≤ i) (loc : i < d.F+m ∨ next (d.gate o) b ≤ i) :=
    (r.high i (by omega) loc).trans (f.ready.high i hi)
  have pastF : d.F ≤ next (d.gate o) b := (Nat.le_add_right d.F m).trans (past (d.gate o) b)
  obtain ⟨live, pc, free, _⟩ := r.control
  rw [f.path.next] at pc
  refine ⟨r, live, wf, pc, free, old, ?_,
    (r.held 190 (.inr (.inr (.inr rfl)))).trans f.ready.anchor,
    (r.held 182 (.inr (.inr (.inl rfl)))).trans f.ready.target,
    fun i hi => (r.held i (.inr (.inl hi))).trans (f.ready.cleared i hi),
    h.arrays.keep h.layout (fun i hi lt => old i hi (.inl (by omega))), ?_,
    r.ports f.ready.input, r.tape f.ready.input.layout⟩
  · intro i hi
    have le := pastF.trans hi
    exact (old i (h.layout.high.trans le) (.inr hi)).trans (h.clean i le)
  · intro i
    have le := Nat.le_add_right d.F i.val
    exact (old _ (h.layout.high.trans le) (.inl (by omega))).trans (h.clean _ le)

namespace Arrived
variable {b : (d.gate o).Draw} (r : Arrived d o P s t endPC b z)
include r

theorem trueTarget : RowAt z.mem (z.mem 182).toNat (ScoreRAM.clearedV d.B d.t) := by
  rw [r.target, Int.toNat_natCast]
  exact r.arrays.target

theorem accepted (ok : (d.gate o).Pass b) :
    GroupEntry.Entry (d.gate o) P t b z ∧ z.pc = s.pc+872 ∧
    GroupBoot.Initial (d.gate o) b z.mem := by
  have e := r.routed.route.resolve_right (fun fail => fail.bad ok)
  exact ⟨e, r.pc.trans (ite_eq_left ok), e.start⟩

theorem rejected (no : ¬ (d.gate o).Pass b) :
    GroupEntry.Miss (d.gate o) P t endPC b z ∧ z.pc = endPC ∧
    z.mem 183 = 0 ∧ z.mem 184 = 0 ∧ z.mem 185 = 0 :=
  ⟨r.routed.route.resolve_left (fun e => no e.ok), r.pc.trans (ite_eq_right no),
    r.routed.control.2.2.2⟩

theorem read : BucketDraw.read (d.gate o).u n (z.mem 104).toNat z = b := by
  rw [r.input.worker.base, Int.toNat_natCast]
  exact (BucketDraw.read_eq r.tape).trans (BucketDraw.decode_encode b)

end Arrived

theorem enter (h : Input d s.mem) (live : s.halted = false)
    (site : Guest.Placed P s.pc (program o endPC s.pc)) :
    ∃ t, SetupRun d o P s t ∧ Guest.Placed P t.pc (GroupEntry.program endPC t.pc) := by
  unfold program at site
  obtain ⟨t, f⟩ := setup_placed h live (Compile.placed_left site)
  have rest := Compile.placed_right site
  rw [image_length, ← f.path.next] at rest
  exact ⟨t, f, rest⟩

/-- Decode the physical draw through the surviving allocator port. -/
def observe (d : Source m n) (o : Side) (x : Exit (d.gate o).Draw) :=
  BucketDraw.read (d.gate o).u n (x.state.mem 104).toNat x.state

/-- The first run ends exactly at the start of GroupEntry. The charged
stage includes that run and all physical paths to the two destinations. -/
structure Call (d : Source m n) (o : Side) (P : Program) (s : State) (endPC : ℕ)
    (t : State) (μ : PMF (Exit (d.gate o).Draw)) : Prop where
  setup : SetupRun d o P s t
  site : Guest.Placed P t.pc (GroupEntry.program endPC t.pc)
  stage : Stage P s (price d P.length endPC) (Truncate.uniform (d.gate o).Draw)
    (Arrived d o P s t endPC) μ

theorem execute (h : Input d s.mem) (live : s.halted = false)
    (site : Guest.Placed P s.pc (program o endPC s.pc)) :
    ∃ t μ, Call d o P s endPC t μ := by
  obtain ⟨t, f, here⟩ := enter h live site
  obtain ⟨ν, entry⟩ := groupEntry f.ready.input f.path.live here
  have stage : Stage P t (GroupEntry.pre (d.gate o) P t +
      GroupEntry.overhead (d.gate o) t.pc endPC) (Truncate.uniform (d.gate o).Draw)
      (Arrived d o P s t endPC) ν := by
    refine ⟨entry.segment, entry.law, ?_⟩
    intro x hx
    obtain ⟨r, time⟩ := entry.post x hx
    exact ⟨arrive h f r (Verdict.run_wellFormed P _ f.well (entry.segment.physical x hx)), time⟩
  obtain ⟨μ, full⟩ := stage.before f.localRun
  exact ⟨t, μ, f, here, SearchFork.weaken full (price_bound f.ready here)⟩

namespace Call
variable {μ : PMF (Exit (d.gate o).Draw)} (c : Call d o P s endPC t μ)
include c

theorem uniform : μ.map (observe d o) = Truncate.uniform (d.gate o).Draw := by
  rw [← c.stage.law, PMF.map, PMF.map]
  exact Flow.bind_on fun x hx => congrArg PMF.pure (c.stage.post x hx).1.read

theorem realize (b : (d.gate o).Draw) :
    ∃ x ∈ μ.support, x.value = b ∧ Arrived d o P s t endPC b x.state ∧
      x.state ∈ (LinftySVP.Algorithm.run P x.ticks s).support ∧
      x.ticks ≤ price d P.length endPC ∧ x.state.time ≤ s.time + price d P.length endPC := by
  have hit := Truncate.mem_uniform b
  rw [← c.stage.law] at hit
  obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).mp hit
  exact ⟨x, hx, rfl, (c.stage.post x hx).1, c.stage.segment.physical x hx,
    c.stage.segment.bounded x hx, (c.stage.post x hx).2⟩

end Call

#print axioms enter
#print axioms arrive
#print axioms execute
#print axioms Call.uniform
#print axioms Call.realize
end CVPRelease.DenseFeed
