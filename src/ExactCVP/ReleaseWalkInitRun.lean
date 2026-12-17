import ExactCVP.ReleaseWalkInitFrame

/-! # The charged run across both sides of the random call -/

namespace CVPRelease.WalkInit

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open TapeRAM (Call Ticket numberLaw numberLaw_mem)

variable {H : Program} {s z : State} {w : Window} {N h tape p F : ℕ} {m : Memory}
  {α : Type} {μ : PMF α} {out ret : α → State} {k j d i : ℕ} {E D : Finset ℕ}

/-- Deterministic work after a random return starts from each actual
exit state. Its duration is fixed but its log-cost charge can vary. -/
theorem append_span (first : Call w H s k d E μ out)
    (tail : ∀ a, Span w H.length H (out a) (ret a) j)
    (wr : ∀ a, WritePrefix H (out a) j D)
    (pc : ∀ a, (ret a).pc = (out a).pc + i) (live : ∀ a, (ret a).halted = false) :
    Call w H s (k+j) (d+i) (E ∪ D) μ ret := by
  refine ⟨?_, ?_, live, ?_, first.bounds.append first.law ?_,
    Pilot.B.drawWritePrefix_map first.law
      (writePrefix_mono first.writes Finset.subset_union_left)
      (fun a => writePrefix_mono (wr a) Finset.subset_union_right)⟩
  · rw [first.resume, PMF.map]
    exact congrArg (PMF.bind μ) (funext fun a => (tail a).run)
  · intro a
    rw [pc, first.pc, Nat.add_assoc]
  · intro a
    have := first.time a
    have := (tail a).time
    rw [Nat.mul_add]
    omega
  · intro u hu
    obtain ⟨a, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hu
    exact (tail a).prefix

/-- Witnesses of the handoff in the original program. The full multiplier
subroutine starts at offset 29. The final word copy starts at offset 81. -/
structure Phases (w : Window) (H : Program) (s : State) (N h tape p : ℕ)
    (start mid : State) (draw ret : Ticket (Walk.multiplierBits N h) → State) : Prop where
  setup : Span w H.length H s start (prepareTicks h)
  setupWrites : WritePrefix H s (prepareTicks h) prepareWrites
  entry : start.pc = s.pc + 29
  live : start.halted = false
  staged : Staged start.mem N h tape p
  placed : At H start.pc (TapeRAM.image TapeRAM.multiplierText start.pc)
  multiplier : TapeRAM.MultiplierRun w H start tape N h mid draw
  copy : ∀ r, Span w H.length H (draw r) (ret r) 1
  copyWrites : ∀ r, WritePrefix H (draw r) 1 {215}
  next : ∀ r, (ret r).pc = (draw r).pc + 1
  running : ∀ r, (ret r).halted = false
  copied : ∀ r, (ret r).mem 215 = (r.val : ℤ)

variable {start mid : State} {draw finish : Ticket (Walk.multiplierBits N h) → State}

theorem Phases.call (path : Phases w H s N h tape p start mid draw finish) :
    Call w H s (ticks N h) 82 (writes tape N h) (numberLaw (Walk.multiplierBits N h)) finish :=
  (append_span path.multiplier.call path.copy path.copyWrites path.next path.running).prepend
    path.setup path.entry path.setupWrites

theorem Phases.saved (path : Phases w H s N h tape p start mid draw finish)
    (high : 258 ≤ tape) (r : Ticket (Walk.multiplierBits N h)) :
    Saved (finish r).mem N h tape p r := by
  have mem : finish r ∈ (run H 1 (draw r)).support := by rw [(path.copy r).run]; simp
  have fr := (path.copyWrites r).frame _ le_rfl _ mem
  have before := path.multiplier.call.frame (numberLaw_mem r)
  have stage := path.staged.frame high (frame_union_trans before fr)
  refine ⟨stage, path.copied r, (fr 20 (by decide)).trans (path.multiplier.register r).1, ?_, ?_⟩
  · obtain ⟨t, rfl⟩ := (Draw.ticket_bijective _).surjective r
    exact (path.multiplier.number.prepared t).frame fr (by decide) (by decide)
      (by decide) (by decide)
  · rintro t rfl i
    exact (fr _ (by rw [Finset.mem_singleton]; omega)).trans
      (path.multiplier.number.resident t i)

/-- The path is proved for every placement and for every input to the
code, independently of how the original encoded block was obtained. -/
theorem phases (b : Room w N h p) (pos : 0 < h) (high : 258 ≤ tape)
    (fits : tape + Walk.multiplierBits N h ≤ w.hi) (a : Args s.mem N h tape p)
    (live : s.halted = false) (placed : At H s.pc (code s.pc)) :
    ∃ start mid draw finish, Phases w H s N h tape p start mid draw finish := by
  obtain ⟨u, steps, stage, _, pre⟩ := prepare_exact b pos a
  obtain ⟨v, vm, pc, vl, path⟩ := steps s rfl
  have prep : At H s.pc (TapeRAM.image prepare s.pc) := placed.first
  have span := path H live prep H.length (Pilot.B.drawPlacement_end prep (by decide))
  have ready : Staged v.mem N h tape p := vm.symm ▸ stage
  have main : At H v.pc (TapeRAM.image TapeRAM.multiplierText v.pc) := by
    rw [pc]
    exact placed.second.first
  obtain ⟨mid, draw, mult⟩ := TapeRAM.multiplier_run high fits b.draw ready.args (vl live) main
  let finish := fun r => Pilot.B.drawExec saveOps (draw r)
  have last (r : Ticket (Walk.multiplierBits N h)) :
      Span w H.length H (draw r) (finish r) 1 ∧ WritePrefix H (draw r) 1 {215} ∧
      (finish r).pc = (draw r).pc + 1 ∧ (finish r).halted = false ∧
      (finish r).mem 215 = (r.val : ℤ) := by
    have st := ready.frame high
      (frame_mono (mult.call.frame (numberLaw_mem r)) Finset.subset_union_left)
    have atSave : At H (draw r).pc (TapeRAM.image (block saveOps) (draw r).pc) := by
      rw [mult.call.pc, pc]
      exact placed.second.second
    exact (save_ok b pos st r (mult.register r).1).placed (s := draw r) (mult.call.live r)
      atSave (Pilot.B.drawPlacement_end atSave (by decide))
  exact ⟨v, mid, draw, finish, span, pre H s rfl live prep, pc, vl live, ready, main, mult,
    fun r => (last r).1, fun r => (last r).2.1, fun r => (last r).2.2.1,
    fun r => (last r).2.2.2.1, fun r => (last r).2.2.2.2⟩

/-- A prefix certificate on the fixed text, independent of the host and PC.
The deterministic phases and every possible tape use the same write set. -/
theorem prefixIn (pos : 0 < h) (high : 258 ≤ tape) (a : Args m N h tape p) :
    PrefixIn text m (ticks N h) (writes tape N h) := by
  rintro H s rfl live placed
  obtain ⟨_, _, _, _, path⟩ := phases (room N h p (F := tape + Walk.multiplierBits N h)
    (by omega)) pos high le_rfl a live placed
  exact path.call.writes

theorem input_prefixIn {x : Block N} {base dst : ℕ} (a : Input m x base dst tape p F) :
    PrefixIn text m (ticks N (height x)) (writes tape N (height x)) :=
  prefixIn (Nat.succ_pos _) a.tapeHigh a.toArgs

#print axioms phases
#print axioms Phases.call
#print axioms Phases.saved
#print axioms prefixIn

end CVPRelease.WalkInit
