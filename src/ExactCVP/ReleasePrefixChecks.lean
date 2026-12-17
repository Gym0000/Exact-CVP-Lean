import ExactCVP.ReleasePrefixPlaced

/-!
Boundary executions. Each input is installed over arbitrary old memory. Destination
words, control, and scratch are left untouched when forming the entry memory.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered.Main
open RSA.RAM.Lib RSA.RAM.Lib.Compose

namespace CVPRelease.Prefix.Boundary

/-- A small window for adjacent buffers beginning directly above the break cell. -/
def win (hi width : ℕ) : Window := ⟨258, hi, width, by decide⟩

noncomputable def mount (m : Memory) (p q n : ℕ) : Memory :=
  ((m.update 200 (p : ℤ)).update 201 (q : ℤ)).update 202 (n : ℤ)

theorem mounted (m : Memory) (p q n : ℕ) : Descriptor (mount m p q n) p q n := by
  constructor <;> simp [mount, Finsupp.update_apply]

/-- A zero-bit data budget suffices even for a nonempty all-zero table. -/
theorem zeros (m : Memory) :
    Runs (win 262 0) prefixText (mount ((m.update 258 0).update 259 0) 258 260 2)
      27 (writes 260 2) (fun u => u 260 = 0 ∧ u 261 = 0 ∧ u 25 = 0 ∧ u 257 = m 257) := by
  let v := mount ((m.update 258 0).update 259 0) 258 260 2
  have h : Layout (win 262 0) 258 260 2 := by constructor <;> simp [apart, win]
  have src : WordsAt v 258 (encode [0, 0]) := by
    simp [encode, wordsAt_cons, v, mount, Finsupp.update_apply]
  apply (prefix_run (ws := [0, 0]) (m := v) (b := 0) h (mounted ..) src
    (by simp) le_rfl).result
  intro u f r
  have keep : u 257 = v 257 := f _ (by rw [mem_writes]; omega)
  exact ⟨r.cell (i := 0) (by decide), r.cell (i := 1) (by decide), r.total,
    keep.trans (by simp [v, mount, Finsupp.update_apply])⟩

/-- Output immediately below input. The only weight exceeds the entire address limit. -/
theorem singleton (m : Memory) :
    Runs (win 260 10) prefixText (mount (m.update 259 1023) 259 258 1)
      17 (writes 258 1) (fun u => u 258 = 1023 ∧ u 25 = 1023 ∧ u 259 = 1023 ∧
        u 26 = m 26 ∧ u 255 = m 255) := by
  let v := mount (m.update 259 1023) 259 258 1
  have h : Layout (win 260 10) 259 258 1 := by constructor <;> simp [apart, win]
  have src : WordsAt v 259 (encode [1023]) := by
    simp [encode, wordsAt_cons, v, mount, Finsupp.update_apply]
  apply (prefix_run (ws := [1023]) (m := v) (b := 10) h (mounted ..) src
    (by simp) le_rfl).result
  intro u f r
  exact ⟨r.cell (i := 0) (by decide), r.total, wordsAt_get r.source 0 (by decide),
    r.saved.trans (by simp [v, mount, Finsupp.update_apply]),
    (h.readOnly f 255 (by decide) (by decide)).trans (by simp [v, mount, Finsupp.update_apply])⟩

/-- The two nonzero weights fit in eight bits separately. The sum needs nine.
The zero at index one is skipped even for the first ticket after the plateau. -/
theorem plateau (m : Memory) :
    Runs (win 264 8) prefixText
      (mount (((m.update 258 255).update 259 0).update 260 255) 258 261 3)
      37 (writes 261 3) (fun u => u 261 = 255 ∧ u 262 = 255 ∧ u 263 = 510 ∧ u 25 = 510 ∧
        TicketCell u 261 3 254 0 ∧ TicketCell u 261 3 255 2) := by
  let v := mount (((m.update 258 255).update 259 0).update 260 255) 258 261 3
  have h : Layout (win 264 8) 258 261 3 := by constructor <;> simp [apart, win]
  have src : WordsAt v 258 (encode [255, 0, 255]) := by
    simp [encode, wordsAt_cons, v, mount, Finsupp.update_apply]
  apply (prefix_run (ws := [255, 0, 255]) (m := v) (b := 8) h (mounted ..) src
    (by simp) le_rfl).result
  intro u _ r
  exact ⟨r.cell (i := 0) (by decide), r.cell (i := 1) (by decide), r.cell (i := 2) (by decide),
    r.total, (r.ticket_iff (i := 0) (by decide)).mpr (by decide),
    (r.ticket_iff (i := 2) (by decide)).mpr (by decide)⟩

/-- A later negative minimum, a positive cost, and two distinct occurrences of the
minimum. The difference 10 requires one more bit than any signed input magnitude. -/
theorem negativeTies (m : Memory) :
    Runs (win 266 3) gapText
      (mount ((((m.update 262 (-2)).update 263 (-7)).update 264 3).update 265 (-7)) 262 258 4)
      97 (writes 258 4) (fun u => u 26 = -7 ∧ u 258 = 5 ∧ u 259 = 0 ∧
        u 260 = 10 ∧ u 261 = 0 ∧ u 265 = -7 ∧ u 266 = m 266) := by
  let v := mount ((((m.update 262 (-2)).update 263 (-7)).update 264 3).update 265 (-7)) 262 258 4
  have h : Layout (win 266 3) 262 258 4 := by constructor <;> simp [apart, win]
  have src : WordsAt v 262 [-2, -7, 3, -7] := by
    simp [wordsAt_cons, v, mount, Finsupp.update_apply]
  apply (gap_run (xs := [-2, -7, 3, -7]) (m := v) (by decide) h (mounted ..) src
    (by decide)).result
  intro u f r
  have keep : u 266 = v 266 := f _ (by simp)
  exact ⟨r.minimum, r.cell (i := 0) (by decide), r.cell (i := 1) (by decide),
    r.cell (i := 2) (by decide), r.cell (i := 3) (by decide), wordsAt_get r.source 3 (by decide),
    keep.trans (by simp [v, mount, Finsupp.update_apply])⟩

theorem negativeSingleton (m : Memory) :
    Runs (win 260 4) gapText (mount (m.update 258 (-9)) 258 259 1)
      34 (writes 259 1) (fun u => u 26 = -9 ∧ u 259 = 0 ∧ u 258 = -9) := by
  let v := mount (m.update 258 (-9)) 258 259 1
  have h : Layout (win 260 4) 258 259 1 := by constructor <;> simp [apart, win]
  have src : WordsAt v 258 [-9] := by simp [wordsAt_cons, v, mount, Finsupp.update_apply]
  apply (gap_run (xs := [-9]) (m := v) (by decide) h (mounted ..) src (by decide)).result
  intro u _ r
  exact ⟨r.minimum, r.cell (i := 0) (by decide), wordsAt_get r.source 0 (by decide)⟩

/-- Sharing a last cell or crossing the exclusive end violates the layout. -/
theorem rejectedLayouts :
    ¬ Layout (win 262 8) 258 259 2 ∧ ¬ Layout (win 261 8) 258 260 2 ∧
    ¬ Layout (win 262 8) 257 260 2 := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact (by unfold apart; decide : ¬ apart 258 2 259 2) h.separated
  · exact (by decide : ¬ 260+2 ≤ 261) h.writeEnd
  · exact Nat.lt_irrefl _ h.src

end CVPRelease.Prefix.Boundary
