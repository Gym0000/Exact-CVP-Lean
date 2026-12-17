import ExactCVP.ReleasePickTicketZero
import ExactCVP.ReleasePickTicketBuild

/-! # Placed tests on a non-power-of-two total and a plateau -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.PickTicket

namespace Boundary

open Weights.Pure (total)

def weights : Fin 5 → ℕ := ![0,1,0,2,0]

theorem cumulative : Weights.cumulative weights = ![0,1,1,3,3] := by
  funext i
  fin_cases i <;> decide

/-- Words 3, 1, 0. The last would choose a different row if it were used. -/
def mixed : Weights.FlatTape (total weights) 3 := ![true,true,false,true,false,false]
def allBad : Weights.FlatTape (total weights) 3 := fun _ => true

noncomputable def resident (m : Memory) : Memory :=
  ((((m.update 258 0).update 259 1).update 260 1).update 261 3).update 262 3

noncomputable def input (m : Memory) (x : Fin 6 → Bool) : Memory :=
  let t := (((((m.update 263 (Pilot.B.tag (x 0))).update 264 (Pilot.B.tag (x 1))).update
    265 (Pilot.B.tag (x 2))).update 266 (Pilot.B.tag (x 3))).update 267
    (Pilot.B.tag (x 4))).update 268 (Pilot.B.tag (x 5))
  mount (resident t) 258 5 3 263 3

theorem input_ok (m : Memory) (x : Weights.FlatTape (total weights) 3) :
    Entry (input m x) 258 263 weights 3 x := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · simp [input, mount, Finsupp.update_apply]
  · simp [input, mount, Finsupp.update_apply]
  · intro i
    rw [cumulative]
    fin_cases i <;> simp [input, mount, resident, Finsupp.update_apply]
  · simp [input, mount, Finsupp.update_apply]
  · simp [input, mount, Finsupp.update_apply]
  · simp [input, mount, Finsupp.update_apply]
  · apply Draw.tagged_ofFn_iff.mpr
    intro j
    change Fin 6 at j
    fin_cases j <;> simp [input, mount, resident, Finsupp.update_apply]

theorem counts :
    ticks weights mixed = 145 ∧ ticks weights allBad = 134 ∧
    budget 5 (total weights) 3 = 183 := by
  unfold ticks loopTicks extraTicks
  rw [cumulative]
  decide

theorem mixed_reads :
    reads 258 263 weights mixed =
      [(262,3), (263,2), (264,2), (265,1), (266,2), (260,1), (262,3), (261,3)] := by
  unfold reads loopReads searchReads Lookup.probes
  rw [cumulative]
  decide

/-- On a true exit flag there was no search. This returns the very same row
as the mixed tape, and every one of the six tags was loaded. -/
theorem timeout (m : Memory) :
    ∃ z, Ticket.Path (window 258 5 263 3 3) writes pickText (input m allBad) z 134
        [(262,3), (263,2), (264,2), (265,2), (266,2), (267,2), (268,2)] ∧
      z 215 = 3 ∧ z 216 = 1 ∧ z 260 = 1 := by
  obtain ⟨z, path, out⟩ := pick_path (by decide) (window_bounds (by decide) (by decide))
    (input_ok m allBad)
  rw [counts.2.1] at path
  have cell := out.cells 2
  rw [cumulative] at cell
  exact ⟨z, path, out.answer, out.status, cell⟩

/-- Equality with 3 rejects. Equality with the repeated 1 skips both cells.
The third block remains unread. The PC, time and frame refer to the same return. -/
theorem plateau {P : Program} {s : State} (m : Memory) (mem : s.mem = input m mixed)
    (live : s.halted = false) (code : At P s.pc (fragment ctl (lowered pickText) s.pc)) :
    ∃ z, run P 145 s = PMF.pure z ∧ z.pc = s.pc + 74 ∧ z.halted = false ∧
      z.mem 215 = 3 ∧ z.mem 216 = 0 ∧ z.mem 220 = m 220 ∧ z.mem 239 = m 239 ∧
      z.mem 258 = 0 ∧ z.mem 259 = 1 ∧ z.mem 260 = 1 ∧ z.mem 261 = 3 ∧ z.mem 262 = 3 ∧
      Ticket.Executed P writes s 145
        [(262,3), (263,2), (264,2), (265,1), (266,2), (260,1), (262,3), (261,3)] ∧
      (∀ v, ¬ Ticket.Loaded P s 145 267 v) ∧
      z.time ≤ s.time + (window 258 5 263 3 3).unit (s.pc+74) * 145 := by
  have e : Entry s.mem 258 263 weights 3 mixed := mem.symm ▸ input_ok m mixed
  obtain ⟨z, f⟩ := pick_placed (by decide) (window_bounds (by decide) (by decide)) e live code
  have cells := f.result.cells
  rw [cumulative] at cells
  have trace := f.toPlaced.trace
  rw [counts.1, mixed_reads] at trace
  have clock := (f.span (s.pc+74) le_rfl).time
  rw [counts.1] at clock
  have returned := f.toPlaced.returned
  rw [counts.1] at returned
  refine ⟨z, returned, f.pc, f.live, f.result.answer, f.result.status,
    (f.toPlaced.frame 220 (by simp)).trans ?_, (f.toPlaced.frame 239 (by simp)).trans ?_,
    cells 0, cells 1, cells 2, cells 3, cells 4, trace, ?_, clock⟩
  · simp [mem, input, mount, resident, Finsupp.update_apply]
  · simp [mem, input, mount, resident, Finsupp.update_apply]
  · intro v
    rw [trace.loaded_iff]
    simp

/-- The scalar exceeds the address capacity. The array and the ten tags
all fit below the register bank used for the descriptor. -/
def heavy : Fin 1 → ℕ := fun _ => 1024
def ones : Weights.FlatTape (total heavy) 1 := fun _ => true

noncomputable def wideInput (m : Memory) : Memory :=
  let a := ((((m.update 100 2).update 101 2).update 102 2).update 103 2).update 104 2
  let b := ((((a.update 105 2).update 106 2).update 107 2).update 108 2).update 109 2
  mount (b.update 110 1024) 110 1 1 100 0

theorem wide_entry (m : Memory) : Entry (wideInput m) 110 100 heavy 0 ones := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · simp [wideInput, mount, Finsupp.update_apply]
  · simp [wideInput, mount, Finsupp.update_apply]
  · intro i
    have val : Weights.cumulative heavy i = 1024 := by fin_cases i; decide
    rw [val, Subsingleton.elim i 0]
    simp [wideInput, mount, Finsupp.update_apply]
  · simp [wideInput, mount, Finsupp.update_apply]
  · simp [wideInput, mount, Finsupp.update_apply]
  · simp [wideInput, mount, Finsupp.update_apply]
  · apply Draw.tagged_ofFn_iff.mpr
    intro j
    change Fin 10 at j
    fin_cases j <;> simp [wideInput, mount, Finsupp.update_apply, ones, Pilot.B.tag]

/-- The maximum ten-bit word 1023 succeeds at total 1024. The single
cumulative word occurs twice, first as the total and then as the only probe. -/
theorem power_of_two (m : Memory) :
    ∃ z, Ticket.Path ⟨258,258,11,by decide⟩ writes pickText (wideInput m) z 215
        [(110,1024), (100,2), (101,2), (102,2), (103,2), (104,2), (105,2), (106,2),
         (107,2), (108,2), (109,2), (110,1024)] ∧ z 215 = 0 ∧ z 216 = 0 := by
  have b : Bounds ⟨258,258,11,by decide⟩ 110 1 100 1 (total heavy) := by
    refine ⟨by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩
    · intro i hi
      rw [mem_writes]
      omega
    · intro j hj
      change j < 10 at hj
      rw [mem_writes]
      omega
  have cum : Weights.cumulative heavy = fun _ => 1024 := by
    funext i
    fin_cases i
    decide
  obtain ⟨z, path, out⟩ := pick_path (by decide) b (wide_entry m)
  unfold ticks loopTicks extraTicks reads loopReads searchReads Lookup.probes at path
  rw [cum] at path
  exact ⟨z, path, out.answer, out.status⟩

end Boundary

#print axioms Boundary.counts
#print axioms Boundary.mixed_reads
#print axioms Boundary.power_of_two
#print axioms Boundary.timeout
#print axioms Boundary.plateau

end CVPRelease.PickTicket
