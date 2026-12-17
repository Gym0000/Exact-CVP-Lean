import ExactCVP.ReleaseLookupPair

/-!
# Boundary executions

Only the input words and descriptor registers are installed over arbitrary
old memory. In particular no destination word or old answer is initialized.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Lookup

namespace Boundary

open Prefix.Boundary (win mount)

noncomputable def entry (m : Memory) (p q N t : ℕ) : Memory :=
  (mount m p q N).update 203 (t : ℤ)

theorem descriptor (m : Memory) (p q N t : ℕ) :
    Prefix.Descriptor (entry m p q N t) p q N := by
  constructor <;> simp [entry, mount, Finsupp.update_apply]

/-- Two zero weights need zero input bits. Ticket zero already misses.
Reuse with a different charged ticket returns the same sentinel. -/
theorem zeros (m : Memory) :
    Runs (win 262 2) lookupText (entry ((m.update 258 0).update 259 0) 258 260 2 0)
      64 (writes 260 2) (fun u =>
        u 20 = 2 ∧ u 260 = 0 ∧ u 261 = 0 ∧ u 257 = m 257 ∧
        Runs (win 262 2) reuseText (u.update 203 3) 36 reuseWrites
          (fun v => v 20 = 2 ∧ v 202 = 3 ∧ v 260 = 0 ∧ v 261 = 0)) := by
  let A : Fin 2 → ℕ := fun _ => 0
  let v := entry ((m.update 258 0).update 259 0) 258 260 2 0
  have h : Prefix.Layout (win 262 2) 258 260 2 := by constructor <;> simp [win, apart]
  have src : WordsAt v 258 (Prefix.encode (List.ofFn A)) := by
    rw [show List.ofFn A = [0, 0] by decide]
    simp [v, entry, mount, Prefix.encode, wordsAt_cons, Finsupp.update_apply]
  have cells (u : Memory) (t : ℕ) (r : Result (win 262 2) 258 260 0 A t u) :
      u 260 = 0 ∧ u 261 = 0 := by
    have eq : Weights.cumulative A = fun _ => 0 := by funext i; fin_cases i <;> decide
    have x := r.cells 0
    have y := r.cells 1
    rw [eq] at x y
    exact ⟨x, y⟩
  rw [show 64 = budget 2 by decide, show 36 = reuseBudget 2 by decide]
  apply (lookup_runs (b := 0) (t := 0) (by decide) h (descriptor ..) src
    (by simp [entry]) (by decide) (by decide) (by decide)).result
  intro u fr r
  have keep : u 257 = v 257 := fr 257 (by simp)
  exact ⟨r.all_zero (fun _ => rfl), (cells u _ r).1, (cells u _ r).2,
    keep.trans (by simp [v, entry, mount, Finsupp.update_apply]),
    (r.again 3 (by decide)).result fun z _ a =>
      ⟨a.all_zero (fun _ => rfl), a.ticketReg, cells z _ a⟩⟩

/-- The ticket may exceed the entire address space and the sum-width bound.
The window pays for all sixteen ticket bits. The adjacent output is below the input. -/
theorem wide_miss (m : Memory) :
    Runs (win 260 16) lookupText (entry (m.update 259 1023) 259 258 1 65535)
      41 (writes 258 1) (fun u => u 20 = 1 ∧ u 258 = 1023 ∧ u 259 = 1023 ∧
        u 200 = 258 ∧ u 201 = 1 ∧ u 202 = 65535 ∧ u 203 = 65535) := by
  let A : Fin 1 → ℕ := fun _ => 1023
  let v := entry (m.update 259 1023) 259 258 1 65535
  have h : Prefix.Layout (win 260 16) 259 258 1 := by constructor <;> simp [win, apart]
  have src : WordsAt v 259 (Prefix.encode (List.ofFn A)) := by
    rw [show List.ofFn A = [1023] by decide]
    simp [v, entry, mount, Prefix.encode, wordsAt_cons, Finsupp.update_apply]
  rw [show 41 = budget 1 by decide]
  apply (lookup_runs (b := 10) (t := 65535) (by decide) h (descriptor ..) src
    (by simp [entry]) (by decide) (by decide) (by decide)).result
  intro u _ r
  have last := r.toResident.toTable.last
  rw [show Weights.total A = 1023 by decide] at last
  exact ⟨r.miss.mpr (by decide), last, r.toResident.toTable.input 0,
    r.ptr, r.len, r.ticketReg, r.supplied⟩

/-- Leading, internal and trailing zero weights. -/
def weights : Fin 5 → ℕ := ![0, 255, 0, 255, 0]

theorem cumulative : Weights.cumulative weights = ![0, 255, 255, 510, 510] := by
  funext i
  fin_cases i <;> decide

noncomputable def sample (m : Memory) : Memory :=
  (entry (((((m.update 263 0).update 264 255).update 265 0).update 266 255).update 267 0)
    263 258 5 254).update 204 255

theorem sample_input (m : Memory) :
    WordsAt (sample m) 263 (Prefix.encode (List.ofFn weights)) := by
  rw [show List.ofFn weights = [0, 255, 0, 255, 0] by decide]
  simp [sample, entry, mount, Prefix.encode, wordsAt_cons, Finsupp.update_apply]

theorem counts :
    ticks weights 254 = 103 ∧ reuseTicks weights 255 = 45 ∧ reuseTicks weights 510 = 36 ∧
    budget 5 = 107 ∧ reuseBudget 5 = 49 := by
  unfold ticks reuseTicks
  rw [cumulative]
  decide

/-- The two sides of a plateau in a single arbitrary placement. After the
two physical returns, a third ticket exactly at the total returns the sentinel. -/
theorem plateau {P : Program} {s : State} (m : Memory) (mem : s.mem = sample m)
    (live : s.halted = false) (placed : At P s.pc (fragment ctl (lowered pairText) s.pc)) :
    ∃ y z, run P 103 s = PMF.pure y ∧ run P 148 s = PMF.pure z ∧
      y.mem 20 = 1 ∧ z.mem 20 = 3 ∧ z.mem 258 = 0 ∧ z.mem 259 = 255 ∧
      z.mem 260 = 255 ∧ z.mem 261 = 510 ∧ z.mem 262 = 510 ∧ z.mem 266 = 255 ∧
      z.mem 257 = m 257 ∧ z.pc = s.pc + 63 ∧ z.halted = false ∧
      z.time ≤ s.time + (win 268 11).unit (s.pc + 63) * 148 ∧
      Runs (win 268 11) reuseText (z.mem.update 203 510) 49 reuseWrites
        (fun u => u 20 = 5 ∧ u 262 = 510) := by
  have h : Prefix.Layout (win 268 11) 263 258 5 := by constructor <;> simp [win, apart]
  have d : Prefix.Descriptor s.mem 263 258 5 := by
    constructor <;> simp [mem, sample, entry, mount, Finsupp.update_apply]
  have src : WordsAt s.mem 263 (Prefix.encode (List.ofFn weights)) := mem.symm ▸ sample_input m
  obtain ⟨y, z, first, second, both⟩ := pair_placed (A := weights) (b := 8)
    (t := 254) (next := 255) (by decide) h d src
    (by simp [mem, sample, entry, Finsupp.update_apply]) (by simp [mem, sample])
    (by decide) (by decide) (by decide) (by decide) live placed
  have one := first.toPlaced.returned
  have two := both.returned
  rw [counts.1] at one
  rw [counts.1, counts.2.1] at two
  have cells := second.result.cells
  rw [cumulative] at cells
  have keep := both.frame 257 (by simp [nextWrites])
  rw [mem] at keep
  rw [show 49 = reuseBudget 5 from counts.2.2.2.2.symm]
  refine ⟨y, z, one, two, first.result.pure_ticket (by decide),
    second.result.pure_ticket (by decide), cells 0, cells 1, cells 2, cells 3, cells 4,
    second.result.toResident.toTable.input 3, keep.trans ?_, both.pc, both.live, ?_, ?_⟩
  · simp [sample, entry, mount, Finsupp.update_apply]
  · have clock := (both.span (s.pc + 63) le_rfl).time
    rw [counts.1, counts.2.1] at clock
    exact clock
  · apply (second.result.again 510 (by decide)).result
    intro v _ r
    have last := r.toResident.toTable.last
    rw [show Weights.total weights = 510 by decide] at last
    exact ⟨r.miss.mpr (by decide), last⟩

/-- An actual caller image with seven preceding instructions and a trailing
halt. Both returns occur before the halt, for arbitrary initial clock and peak. -/
theorem relocated (m : Memory) (time peak : ℕ) :
    let s : State := ⟨7, sample m, false, time, peak⟩
    let P := List.replicate 7 (.halt : Instr) ++ fragment ctl (lowered pairText) 7 ++ [.halt]
    ∃ y z, run P 103 s = PMF.pure y ∧ run P 148 s = PMF.pure z ∧
      y.mem 20 = 1 ∧ z.mem 20 = 3 ∧ z.pc = 70 ∧ z.halted = false ∧
      z.time ≤ time + (win 268 11).unit 70 * 148 := by
  intro s P
  have placed : At P s.pc (fragment ctl (lowered pairText) s.pc) :=
    (At.self P).left.right
  obtain ⟨y, z, first, both, a, b, _, _, _, _, _, _, _, pc, live, clock, _⟩ :=
    plateau m rfl rfl placed
  exact ⟨y, z, first, both, a, b, pc, live, clock⟩

/-- A shared endpoint cell would corrupt an input. A fifteen-bit ticket
allowance cannot pay for the wide singleton test. -/
theorem rejected :
    ¬ Prefix.Layout (win 262 2) 258 259 2 ∧
    ¬ bits (65535 : ℤ) ≤ (win 260 15).width := by
  exact ⟨fun h => (by unfold apart; decide : ¬ apart 258 2 259 2) h.separated, by decide⟩

end Boundary
end CVPRelease.Lookup
