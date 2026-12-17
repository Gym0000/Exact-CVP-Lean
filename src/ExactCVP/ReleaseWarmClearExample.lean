import ExactCVP.ReleaseWarmClearBoundary

/-!
# Placed execution with a protected gap

Only the original fields, three tags and argument registers are installed.
All destination cells and temporaries inherit arbitrary old values. This
checks the witness at nonzero PC with a free continuation and incoming clocks.
-/

namespace CVPRelease.WarmClear

open LinftySVP.Algorithm (Memory bits addressBits State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun RowAt TableAt)
open Spec (Basis fractions rows)
open ActualTags (queries bitLift)

namespace Boundary
open WarmTargets (packed)
open TapeRAM (image)
open LinftySVP.Algorithm (Instr run_add)

variable {s : Memory} {P : Program} {x : State}

theorem expected (out : Result (packed 258 2 3) 290 4 matrix target tags s) : Expected s := by
  have left := out.left
  have right := out.right
  rw [example_queries] at left right
  obtain ⟨al, bl, cl, dl⟩ := example_left left
  obtain ⟨ar, br, cr, dr⟩ := example_right right
  have normalized := WarmTargets.packed_result out.warm
  rw [example_queries] at normalized
  have shifted := Edge.rowAt_iff_words.mp out.shift
  refine ⟨?_, ?_, ?_, ?_, al, bl, cl, dl, ar, br, cr, dr, out.next⟩
  · rw [show source = fractions (rows matrix) ++ fractions (List.ofFn target) by decide +kernel]
    apply OutStream.words_append ((WarmTargets.matrix_words ..).mp out.warm.input.matrix)
    rw [raw_length]
    exact (WarmTargets.array_words ..).mp out.warm.input.target
  · have data := Edge.rowAt_iff_words.mp
      (show RowAt s 274 (fun i => Pilot.B.tag (tags i)) from out.warm.input.tape)
    rw [show (List.ofFn fun i => Pilot.B.tag (tags i)) = [2,1,2] by decide +kernel] at data
    exact data
  · rw [show [0,1,-1,3,-1,4,-3,4] = fractions (List.ofFn first) ++ fractions (List.ofFn second)
      by decide +kernel]
    exact normalized
  · rw [show List.ofFn (bitLift tags) = [1,0,1] by decide +kernel] at shifted
    exact shifted

/-- Arbitrary old contents, including the gap 285–289 and the first word
past the two complete tables. -/
theorem rectangle_placed (regs : WarmTargets.Regs x.mem (packed 258 2 3) 3 2)
    (data : WordsAt x.mem 258 source) (tape : WordsAt x.mem 274 [2,1,2])
    (free : x.mem 213 = 290) (live : x.halted = false)
    (here : At P x.pc (image tagged x.pc)) :
    ∃ y j, j ≤ 1335 ∧ run P (2+(j+1160)) x = PMF.pure y ∧
      y.pc = x.pc+406 ∧ y.halted = false ∧ Expected y.mem ∧
      DenomRAM.Billed P x y (2+(j+1160)) ∧
      y.time ≤ x.time + (window 290 2 3 4).unit (x.pc+406)*2497 ∧
      (∀ k ≤ 2+(j+1160), ∀ v ∈ (run P k x).support,
        v.mem 289 = x.mem 289 ∧ v.mem 359 = x.mem 359) ∧
      ∀ fuel, run P (2+(j+1160)+fuel) x = run P fuel y := by
  obtain ⟨y, j, le, h, bill⟩ := tagged_placed (f := 290)
    (WarmTargets.packed_layout (p := 258) (by decide) 2 3 4) (by decide)
    example_fields regs (example_inputs data tape) free live here
  change j ≤ 1335 at le
  refine ⟨y, j, le, h.deterministic, h.next, h.live, expected h.result, bill,
    h.cost.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _), ?_, ?_⟩
  · change 2+(j+1160) ≤ 2497
    omega
  · intro k hk v hv
    have fr := (h.caller k hk v hv).2
    have gap (i : ℕ) (bound : i = 289 ∨ i = 359) :
        i ∉ taggedWrites (packed 258 2 3) 290 2 3 := by
      simp only [taggedWrites, Finset.mem_union, Finset.mem_singleton, WarmTargets.mem_writes,
        WarmTargets.mem_scratch, WarmTargets.mem_computing, WarmTargets.mem_folding,
        packed, footprint, mem_writes, mem_bank, limit_eq]
      omega
    exact ⟨fr 289 (gap _ (.inl rfl)), fr 359 (gap _ (.inr rfl))⟩
  · intro fuel
    change run P (2+(j+ticks 2 3)+fuel) x = _
    rw [run_add, h.deterministic, PMF.pure_bind]

theorem install (s : Memory) (p : ℕ) (xs : List ℤ) :
    ∃ u, WordsAt u p xs ∧ SameOutside (rg p xs.length) s u := by
  induction xs generalizing p with
  | nil => exact ⟨s, wordsAt_nil _ _, SameOutside.refl _ _⟩
  | cons z xs ih =>
    obtain ⟨u, data, fr⟩ := ih (p+1)
    refine ⟨u.update p z, wordsAt_cons.mpr ⟨by simp, fun i => ?_⟩, ?_⟩
    · rw [Finsupp.update_apply, ite_eq_right (by omega)]
      exact data i
    · intro i hi
      rw [mem_rg, List.length_cons] at hi
      rw [Finsupp.update_apply, ite_eq_right (by omega)]
      exact fr _ (by rw [mem_rg]; omega)

/-- Existence of a concrete input state over every dirty background.
Neither the old scalar registers nor the result ranges are initialized here. -/
theorem fixture (old : Memory) :
    ∃ s, WarmTargets.Regs s (packed 258 2 3) 3 2 ∧ WordsAt s 258 source ∧
      WordsAt s 274 [2,1,2] ∧ s 213 = 290 ∧
      SameOutside ((rg 200 8 ∪ {213}) ∪ rg 258 19) old s := by
  obtain ⟨a, regs, fr⟩ := install old 200 [274,3,258,270,277,281,old 206,2]
  obtain ⟨s, data, saved⟩ := install (a.update 213 290) 258 (source ++ [2,1,2])
  obtain ⟨input, tape⟩ := WarmTargets.words_split.mp data
  have keep (i : ℕ) (hi : i < 208) : s i = a i := by
    rw [saved _ (by rw [mem_rg]; omega), Finsupp.update_apply, ite_eq_right (by omega)]
  have prep : SameOutside (rg 200 8 ∪ {213}) old (a.update 213 290) :=
    (fr.mono Finset.subset_union_left).update (by simp) _
  refine ⟨s, ⟨⟨(keep 200 (by decide)).trans (regs 0), (keep 201 (by decide)).trans (regs 1)⟩,
    (keep 202 (by decide)).trans (regs 2), (keep 203 (by decide)).trans (regs 3),
    (keep 204 (by decide)).trans (regs 4), (keep 205 (by decide)).trans (regs 5),
    (keep 207 (by decide)).trans (regs 7)⟩, input, tape, ?_, prep.union_trans saved⟩
  rw [saved 213 (by rw [mem_rg]; omega)]
  simp

theorem relocated (old : Memory) (time peak : ℕ) (rest : Program) :
    let P := List.replicate 17 (.halt : Instr) ++ (image tagged 17 ++ rest)
    ∃ s y k, SameOutside ((rg 200 8 ∪ {213}) ∪ rg 258 19) old s ∧
      k ≤ 2497 ∧ run P k ⟨17,s,false,time,peak⟩ = PMF.pure y ∧
      y.pc = 423 ∧ y.halted = false ∧ Expected y.mem ∧ y.time ≤ time+140323909 ∧
      (∀ i ≤ k, ∀ v ∈ (run P i ⟨17,s,false,time,peak⟩).support,
        v.mem 289 = old 289 ∧ v.mem 359 = old 359) ∧
      ∀ fuel, run P (k+fuel) ⟨17,s,false,time,peak⟩ = run P fuel y := by
  intro P
  obtain ⟨s, regs, data, tape, free, fr⟩ := fixture old
  have here : At P 17 (image tagged 17) := (At.self P).right.left
  obtain ⟨y, j, le, law, pc, live, out, _, clock, safe, resume⟩ :=
    rectangle_placed (x := ⟨17,s,false,time,peak⟩) regs data tape free rfl here
  refine ⟨s, y, 2+(j+1160), fr, by omega, law, pc, live, out, ?_, ?_, resume⟩
  · change y.time ≤ time+(window 290 2 3 4).unit 423*2497 at clock
    rw [show (window 290 2 3 4).unit 423*2497 = 140323909 by decide +kernel] at clock
    exact clock
  · intro i hi v hv
    exact ⟨(safe i hi v hv).1.trans (fr 289 (by decide)),
      (safe i hi v hv).2.trans (fr 359 (by decide))⟩

#print axioms expected
#print axioms rectangle_placed
#print axioms relocated

end Boundary
end CVPRelease.WarmClear
