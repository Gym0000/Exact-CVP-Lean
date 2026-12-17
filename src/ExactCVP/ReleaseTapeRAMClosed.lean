import ExactCVP.ReleaseTapeRAMCost

/-! # Standalone executions starting with exactly the public bit-buffer loader -/

namespace CVPRelease.TapeRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

/-- The input bits need not agree with any generated sample. -/
noncomputable def initial (x : List Bool) := init (loadBits x)

def tapeFuel (L : ℕ) := 8*L+12
def numberFuel (L : ℕ) := 17*L+19

theorem tapeFuel_eq (L : ℕ) : tapeFuel L = 3 + tapeTicks L + 1 := by
  rw [tapeFuel, tape_ticks]
  omega

theorem numberFuel_eq (L : ℕ) : numberFuel L = 3 + numberTicks L + 1 := by
  rw [numberFuel, number_ticks]
  omega

/-- In a closed program the control point immediately before halt is also a
valid return segment. -/
theorem tape_from_input (x : List Bool) :
    Boot (rawWindow x.length) tapeProgram (initial x) x.length tapeText ∧
    TapeRun (rawWindow x.length) tapeProgram (bodyEntry (initial x)) 258 x.length ∧
    Call (rawWindow x.length) tapeProgram (initial x) (3+tapeTicks x.length) 18
      (arguments ∪ tapeWrites 258 x.length) (tapeLaw x.length) (tapeOut (bodyEntry (initial x))) ∧
    Flow.Segment tapeProgram (initial x) (3+tapeTicks x.length)
      (exits (tapeLaw x.length) (tapeOut (bodyEntry (initial x))) (3+tapeTicks x.length)) := by
  obtain ⟨start, writer, call, _⟩ := raw_tape (P := tapeProgram) (s := initial x)
    (w := rawWindow x.length) (L := x.length) le_rfl (loadBits_header x) rfl
    (program_placed (cartridge tapeText))
  exact ⟨start, writer, call, call.segment⟩

theorem number_from_input (x : List Bool) :
    Boot (rawWindow x.length) numberProgram (initial x) x.length numberText ∧
    ∃ ret, NumberRun (rawWindow x.length) numberProgram (bodyEntry (initial x)) 258 x.length ret ∧
      Call (rawWindow x.length) numberProgram (initial x) (3+numberTicks x.length) 33
        (arguments ∪ numberWrites 258 x.length) (numberLaw x.length) ret ∧
      Flow.Segment numberProgram (initial x) (3+numberTicks x.length)
        (exits (numberLaw x.length) ret (3+numberTicks x.length)) := by
  obtain ⟨start, ret, number, call, _⟩ := raw_number (P := numberProgram) (s := initial x)
    (w := rawWindow x.length) (L := x.length) le_rfl le_rfl (loadBits_header x) rfl
    (program_placed (cartridge numberText))
  exact ⟨start, ret, number, call, call.segment⟩

/-- The full state law includes all overwritten cells and the charged halt. -/
theorem tape_closed (x : List Bool) :
    ∃ ret, Closed tapeProgram x (tapeFuel x.length) (closedTime x.length) (tapeLaw x.length) ret ∧
      ∀ t, Prepared (ret t).mem 258 x.length ∧ Resident (ret t).mem 258 t ∧
        SameOutside (arguments ∪ tapeWrites 258 x.length) (loadBits x) (ret t).mem := by
  obtain ⟨_, writer, call, _⟩ := tape_from_input x
  refine ⟨stop ∘ tapeOut (bodyEntry (initial x)), ?_, fun t =>
    ⟨writer.args t, writer.resident t, call.frame (tapeLaw_mem t)⟩⟩
  rw [tapeFuel_eq]
  exact close_poly (x := x) call tapeLaw_mem
    (compileWith_halt ctl (lowered (cartridge tapeText))) (by rw [tapeProgram_length]; decide)
    (by rw [tape_ticks]; omega)

theorem number_closed (x : List Bool) :
    ∃ ret, Closed numberProgram x (numberFuel x.length) (closedTime x.length)
        (Walk.uniform (Nat.two_pow_pos x.length)) ret ∧
      (∀ a, (ret a).mem 20 = (a.val : ℤ) ∧ bits ((ret a).mem 20) ≤ x.length ∧
        SameOutside (arguments ∪ numberWrites 258 x.length) (loadBits x) (ret a).mem) ∧
      ∀ t : Tape x.length, Prepared (ret (Draw.ticket t)).mem 258 x.length ∧
        Resident (ret (Draw.ticket t)).mem 258 t := by
  obtain ⟨_, ret, h, call, _⟩ := number_from_input x
  refine ⟨stop ∘ ret, ?_, fun a =>
    ⟨(h.result a).1, (h.result a).2, call.frame (numberLaw_mem a)⟩,
    fun t => ⟨h.prepared t, h.resident t⟩⟩
  rw [numberFuel_eq]
  exact close_poly (x := x) call numberLaw_mem
    (compileWith_halt ctl (lowered (cartridge numberText))) (by rw [numberProgram_length]; decide)
    (by rw [number_ticks]; omega)

theorem tape_execute (x : List Bool) {fuel : ℕ} (enough : tapeFuel x.length ≤ fuel) :
    (execute tapeProgram x fuel).map (Draw.observe 258 x.length) = tapeLaw x.length := by
  obtain ⟨ret, closed, post⟩ := tape_closed x
  have read : Draw.observe 258 x.length ∘ ret = id := by
    funext t i
    change decide ((ret t).mem (258+i.val) = 2) = t i
    rw [(post t).2.1 i]
    cases t i <;> decide
  rw [closed.later fuel enough, PMF.map_comp, read, PMF.map_id]

theorem number_execute (x : List Bool) {fuel : ℕ} (enough : numberFuel x.length ≤ fuel) :
    (execute numberProgram x fuel).map (readTicket x.length) =
      Walk.uniform (Nat.two_pow_pos x.length) ∧
    (execute numberProgram x fuel).map (fun z => z.mem 20) =
      (Walk.uniform (Nat.two_pow_pos x.length)).map fun a => (a.val : ℤ) := by
  obtain ⟨ret, closed, post, _⟩ := number_closed x
  have read : readTicket x.length ∘ ret = id := by
    funext a
    apply Fin.ext
    change ((ret a).mem 20).toNat % 2^x.length = a.val
    rw [(post a).1, Int.toNat_natCast, Nat.mod_eq_of_lt a.isLt]
  have reg : (fun z : LinftySVP.Algorithm.State => z.mem 20) ∘ ret = fun a => (a.val : ℤ) :=
    funext fun a => (post a).1
  rw [closed.later fuel enough, PMF.map_comp, read, PMF.map_id, PMF.map_comp, reg]
  exact ⟨rfl, rfl⟩

/-- An all-paths contract, including well-tagged false bits. -/
theorem tape_every (x : List Bool) :
    EveryExecution tapeProgram x (tapeFuel x.length) (closedTime x.length) (closedSpace x.length)
      (fun m => Prepared m 258 x.length ∧ ∃ t : Tape x.length, Resident m 258 t) := by
  obtain ⟨_, closed, post⟩ := tape_closed x
  exact closed.every fun t => ⟨(post t).1, t, (post t).2.1⟩

theorem number_every (x : List Bool) :
    EveryExecution numberProgram x (numberFuel x.length) (closedTime x.length) (closedSpace x.length)
      (fun m => Prepared m 258 x.length ∧ bits (m 20) ≤ x.length ∧
        ∃ t : Tape x.length, Resident m 258 t ∧ m 20 = ((Draw.ticket t).val : ℤ)) := by
  obtain ⟨_, closed, post, data⟩ := number_closed x
  apply closed.every
  intro a
  obtain ⟨t, rfl⟩ := (Draw.ticket_bijective x.length).surjective a
  exact ⟨(data t).1, (post _).2.1, t, (data t).2, (post _).1⟩

end CVPRelease.TapeRAM
