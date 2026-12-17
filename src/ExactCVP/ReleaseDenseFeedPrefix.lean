import ExactCVP.ReleaseDenseFeedEntry

/-! # Physical write sets and the timing of the random instructions -/

namespace CVPRelease.DenseFeed
open LinftySVP.Algorithm (Memory State Program run)
open LinftySVP.Algorithm.Structured (SameOutside fragment)
open LinftySVP.Layered LinftySVP.Layered.Main
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open GroupGate (Data)
open BucketDraw (ticks len xp l r)
open CVPRelease.Flow (Exit)

variable {m n pc endPC i : ℕ} {d : Source m n} {o : Side}
  {P : Program} {s t z : State} {u : Memory} {μ : PMF (Exit (d.gate o).Draw)}

/-- The relocatable text through the entire joint worker, before the
transfer to the group bank or the external failure continuation. -/
def jointText (o : Side) : Text := .seq (setup o) GroupGate.jointText

theorem program_eq (o : Side) (endPC pc : ℕ) :
    program o endPC pc = fragment ctl (lowered (jointText o)) pc ++
      GroupEntry.arms (pc+66) endPC := by
  change _ = fragment ctl (.seq (lowered (setup o)) (lowered GroupGate.jointText)) pc ++ _
  rw [LinftySVP.Algorithm.Structured.fragment_seq, size, List.append_assoc]
  have eq : fragment ctl (lowered (setup o)) pc = image o := fixed o pc
  rw [eq]
  rfl

def commonTicks (D : Data m n) :=
  66 + (ticks D.u n + ParityRows.clientTicks D.u n (BucketDraw.k D.u))

def commonWrites (D : Data m n) (o : Side) :=
  writes o ∪ (BucketDraw.writes D.u n D.p ∪
    ParityRows.clientWrites (xp D.u n D.p) (l D.u n D.p) (r D.u n D.p) D.u n)

/-- The common duration ends when the keys have been produced, before
the draw-dependent work. No caller instructions are covered. -/
theorem prefixIn (h : Input d u) (o : Side) :
    PrefixIn (jointText o) u (commonTicks (d.gate o)) (commonWrites (d.gate o) o) := by
  obtain ⟨v, prepared, out⟩ := prepare h o
  have first := prepared.exactRun (ops_length o)
  exact prefixIn_seq first.steps first.writes (GroupGate.prefixIn out.input)

theorem common_safe {D : Data m n} (high : 258 ≤ D.p)
    (hi : i = 190 ∨ (256 < i ∧ i < D.p)) : i ∉ commonWrites D o := by
  simp only [commonWrites, Finset.mem_union, ParityRows.mem_clientWrites]
  rintro (hit | hit | hit)
  · rcases hi with rfl | hi
    · exact anchor_safe o hit
    · exact high_safe o (by omega) hit
  · have := BucketDraw.write_cases hit
    omega
  · obtain ⟨a, b, _⟩ := BucketJoint.order D.u n D.p
    unfold BucketDraw.r at hit
    omega

theorem common_frame (h : Input d s.mem) (live : s.halted = false)
    (site : Guest.Placed P s.pc (program o endPC s.pc))
    (hi : i ≤ commonTicks (d.gate o)) (hz : z ∈ (run P i s).support) :
    SameOutside (commonWrites (d.gate o) o) s.mem z.mem ∧ z.mem 190 = s.mem 190 ∧
    ∀ j, 256 < j → j < d.F+m → z.mem j = s.mem j := by
  rw [program_eq] at site
  have written := prefixIn h o P s rfl live (Compile.placed_left site)
  have frame := written.frame i hi z hz
  have high := (h.layout.gate h.dense o).high
  exact ⟨frame, frame _ (common_safe high (.inl rfl)),
    fun j hj lt => frame j (common_safe high (.inr ⟨hj, lt⟩))⟩

theorem SetupRun.silent (f : SetupRun d o P s t) : BucketDraw.Silent P s 66 := by
  have path := f.path.checked.exactRun f.path.len
  have cert : BucketDraw.Exact (ScheduleRAM.window d.width) (setup o) s.mem 66
      (writes o) (Ready d o s.mem) := ⟨t.mem, path.steps, f.ready, path.frame, path.writes⟩
  apply cert.silent (by rw [size]; decide) _ f.path.start f.path.site
  change (ScheduleRAM.code (setup o) s.pc).all BucketDraw.deterministic = true
  rw [fixed, List.all_eq_true]
  intro op member
  have ok := List.all_eq_true.mp (approved o) op member
  cases op <;> first | rfl | contradiction

/-- The fixed-duration draw cut is before hashing. The physical fair-bit
instructions in the prefixed call start at the shifted offset and are
eight ticks apart, including the zero-bit case. -/
theorem Call.draw (c : Call d o P s endPC t μ) :
    let D := d.gate o
    BucketDraw.CoinSchedule P s (66 + ticks D.u n)
      (66 + (BucketDraw.setupTicks D.u + 6)) (len D.u n) ∧
    (run P (66 + ticks D.u n) s).map (Draw.observe D.p (len D.u n)) =
      Draw.fairBits (len D.u n) ∧
    (run P (66 + ticks D.u n) s).map (BucketDraw.read D.u n D.p) =
      Truncate.uniform D.Draw := by
  intro D
  have place := c.site
  unfold GroupEntry.program at place
  have joint := Compile.placed_left place
  have atDraw := (BucketJoint.split (GroupGate.split joint).1).1
  have h := c.setup.ready.input
  obtain ⟨_, _, _, coins, _, _, _, fair, law, _⟩ := BucketDraw.front_end
    h.layout.pos h.layout.high h.worker c.setup.path.live atDraw
  rw [c.setup.path.resume]
  exact ⟨BucketDraw.CoinSchedule.prepend c.setup.path.run_eq c.setup.silent coins, fair, law⟩

/-- On a particular exit, high writes are confined to the allocated
interval. The anchor is excluded even from the low scratch allowance. -/
def footprint (D : Data m n) (a : D.Draw) :=
  (Finset.range 257).erase 190 ∪ Finset.Ico D.p (next D a)

theorem Arrived.frame {a : (d.gate o).Draw} (f : SetupRun d o P s t)
    (h : Arrived d o P s t endPC a z) :
    SameOutside (footprint (d.gate o) a) s.mem z.mem := by
  intro i away
  by_cases stack : i = 190
  · subst i
    exact h.anchor
  simp only [footprint, Finset.mem_union, Finset.mem_erase, Finset.mem_range,
    Finset.mem_Ico] at away
  exact (h.routed.high i (by omega) (by omega)).trans
    (f.path.frame i (high_safe o (by omega)))

#print axioms jointText
#print axioms program_eq
#print axioms prefixIn
#print axioms common_frame
#print axioms Call.draw
#print axioms Arrived.frame
end CVPRelease.DenseFeed
