import ExactCVP.ReleaseBucketDrawFinish

/-! # Exact placement and the physical tape law

Both deterministic spans are on the caller's clock. The second span is
certified separately at each realized writer exit, including its peak.
-/

namespace CVPRelease.BucketDraw

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open TapeRAM

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Algorithm.LinkedBounds

variable {w : Window} {P : LinftySVP.Algorithm.Program} {s z : LinftySVP.Algorithm.State}
  {m v : LinftySVP.Algorithm.Memory} {u n Q b p d D i j' : ℕ} {E F : Finset ℕ}

structure Leg (w : Window) (P : LinftySVP.Algorithm.Program) (s z : LinftySVP.Algorithm.State)
    (d D : ℕ) (E : Finset ℕ) : Prop where
  span : Span w P.length P s z d
  pc : z.pc = s.pc + D
  live : z.halted = false
  writes : WritePrefix P s d E
  frame : SameOutside E s.mem z.mem

theorem Exact.placed {t : Text} {post : LinftySVP.Algorithm.Memory → Prop}
    (a : Exact w t s.mem d E post) (nonempty : 0 < (lowered t).size)
    (live : s.halted = false) (placed : At P s.pc (image t s.pc)) :
    ∃ z, Leg w P s z d (lowered t).size E ∧ post z.mem := by
  obtain ⟨v, path, ok, fr, wr⟩ := a
  obtain ⟨y, ym, pc, yl, trace⟩ := path s rfl
  have span := trace P live placed P.length (Pilot.B.drawPlacement_end placed nonempty)
  exact ⟨y, ⟨span, pc, yl live, wr P s rfl live placed, ym.symm ▸ fr⟩, ym.symm ▸ ok⟩

/-- Append a live deterministic fragment after a random call without
projecting away the random return state. -/
theorem append_leg {α : Type} {μ : PMF α} {f g : α → LinftySVP.Algorithm.State}
    (first : Call w P s d D E μ f)
    (rest : ∀ a, Leg w P (f a) (g a) i j' F) :
    Call w P s (d+i) (D+j') (E ∪ F) μ g := by
  refine ⟨?_, ?_, fun a => (rest a).live, ?_, first.bounds.append first.law ?_,
    Pilot.B.drawWritePrefix_map first.law (writePrefix_mono first.writes Finset.subset_union_left)
      (fun a => writePrefix_mono (rest a).writes Finset.subset_union_right)⟩
  · rw [LinftySVP.Algorithm.run_add, first.law, PMF.bind_map]
    change (μ.bind fun a => run P i (f a)) = _
    simp_rw [fun a => (rest a).span.run]
    rfl
  · intro a
    rw [(rest a).pc, first.pc, Nat.add_assoc]
  · intro a
    rw [Nat.mul_add]
    have := first.time a
    have := (rest a).span.time
    omega
  · intro y hy
    obtain ⟨a, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    exact (rest a).span.prefix

theorem write_cases (mem : i ∈ writes u n p) :
    (20 ≤ i ∧ i ≤ 23) ∨ (200 ≤ i ∧ i ≤ 213) ∨ i = 256 ∨ (p ≤ i ∧ i < xp u n p) := by
  rw [xp_eq]
  simp only [writes, setupWrites, logWrites, arguments, tapeWrites, writerRegs,
    descriptors, finishWrites, fieldWrites, tableWrites, endWrites, Finset.mem_union,
    Finset.mem_insert, Finset.mem_singleton, mem_rg] at mem
  omega

theorem entry_frame (high : 257 < p) (fr : SameOutside (writes u n p) m v)
    (e : Entry m u n Q b p) : Entry v u n Q b p := by
  apply e.frame fr
  intro a lo hi ha
  have := write_cases ha
  omega

theorem high_frame (fr : SameOutside (writes u n p) m v)
    (addr : ℕ) (hi : 256 < addr) (away : addr < p ∨ xp u n p ≤ addr) : v addr = m addr := by
  apply fr
  intro mem
  have := write_cases mem
  omega

/-- The writer entry, exact call and per-tape suffix are retained as
certificates. No physical state is rebuilt from a memory observation. -/
structure Physical (w : Window) (P : LinftySVP.Algorithm.Program) (s : LinftySVP.Algorithm.State) (u n Q p : ℕ)
    (z : LinftySVP.Algorithm.State) (ret : Tape (len u n) → LinftySVP.Algorithm.State) : Prop where
  before : Leg w P s z (setupTicks u) 19 setupWrites
  args : Args z.mem p (len u n)
  log : LogResult z.mem u
  writer : TapeRun w P z p (len u n)
  after : ∀ t, Leg w P (tapeOut z t) (ret t) 16 16 finishWrites
  call : Call w P s (ticks u n) 50 (writes u n p) (tapeLaw (len u n)) ret
  desc : ∀ t, Desc (ret t).mem u n Q p
  resident : ∀ t, Resident (ret t).mem p t

theorem physical_run (room : Room w u n Q p) (pos : 0 < u) (e : Entry s.mem u n Q b p)
    (live : s.halted = false) (placed : At P s.pc (image code s.pc)) :
    ∃ z ret, Physical w P s u n Q p z ret := by
  obtain ⟨z, init, args, log⟩ := (setup_exact room pos e).placed (by decide) live placed.first
  have tailAt : At P z.pc (image (.seq tapeText finish) z.pc) := by
    rw [init.pc]
    exact placed.second
  have tape := tape_run room.high room.top args init.live tailAt.first
  have suffix (t : Tape (len u n)) :
      ∃ y, Leg w P (tapeOut z t) y 16 16 finishWrites ∧ Desc y.mem u n Q p := by
    have atEnd : At P (tapeOut z t).pc (image finish (tapeOut z t).pc) := by
      rw [tape.call.pc]
      exact tailAt.second
    have fr := tape.call.frame (tapeLaw_mem t)
    have sub : setupWrites ∪ tapeWrites p (len u n) ⊆ writes u n p :=
      Finset.union_subset_union (Finset.Subset.refl _) Finset.subset_union_left
    have entry := entry_frame room.high ((init.frame.union_trans fr).mono sub) e
    have endPath := finish_exact room entry (log.writer room.high fr) (tape.args t)
    exact endPath.placed (by decide) (tape.call.live t) atEnd
  choose ret path desc using suffix
  have whole := (append_leg tape.call path).prepend init.span init.pc init.writes
  exact ⟨z, ret, init, args, log, tape, path, whole, desc,
    fun t => keep_tape room.high (path t).frame (tape.resident t)⟩

theorem prefixIn (high : 257 < p) (pos : 0 < u) (e : Entry m u n Q b p) :
    PrefixIn code m (ticks u n) (writes u n p) := by
  rintro P s rfl live placed
  obtain ⟨_, _, path⟩ := physical_run (w := win u n Q p high) ⟨high, le_rfl, le_rfl⟩
    pos e live placed
  exact path.call.writes

#print axioms append_leg
#print axioms high_frame
#print axioms physical_run
#print axioms prefixIn

end CVPRelease.BucketDraw

