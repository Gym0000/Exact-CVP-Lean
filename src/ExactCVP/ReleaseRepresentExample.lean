import ExactCVP.ReleaseRepresentSample

/-! # A placed test with arbitrary previous contents in all workspace -/

namespace CVPRelease.Represent.Test

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU, run → execute
open LinftySVP.Algorithm.Structured renaming At → AtPC

def bases := adjacent 258 8 1 2
def win := window 258 8 1 2 3

theorem layout : Layout win bases rows.length 1 2 := adjacent_layout (by decide) le_rfl

/-- Input installation for the example. There are no stores at or above
277, where the key array starts. -/
noncomputable def entry (v : Mem) : Mem :=
  let a := ((v.update 258 (-3)).update 259 6).update 260 (-3)
  let b := (((a.update 261 5).update 262 0).update 263 (-2)).update 264 0
  let c := (((b.update 265 (-1)).update 266 0).update 267 4).update 268 0
  let d := (((c.update 269 1).update 270 (-1)).update 271 3).update 272 0
  let f := (((d.update 273 1).update 274 (-1)).update 275 (-2)).update 276 0
  let g := (((f.update 210 1).update 211 2).update 212 258).update 213 260
  let h := ((g.update 214 261).update 215 8).update 216 285
  let i := ((h.update 230 277).update 231 293).update 232 297
  ((i.update 233 301).update 234 305).update 235 313

theorem untouched (v : Mem) (j : ℕ) (free : j < 210 ∨ 216 < j ∧ j < 230 ∨
    235 < j ∧ j < 258 ∨ 277 ≤ j) : entry v j = v j := by
  have ne (a : ℕ) (ha : 210 ≤ a ∧ a ≤ 216 ∨ 230 ≤ a ∧ a ≤ 235 ∨ 258 ≤ a ∧ a ≤ 276) :
      j ≠ a := by omega
  simp [entry, Finsupp.update_apply, ne]

theorem input (v : Mem) : Input bases X V rows (entry v) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
      norm_num [entry, Finsupp.update_apply, bases, adjacent, ParityKeys.adjacent,
        WinnerRAM.adjacent, rows]
  · intro i j
    fin_cases i
    fin_cases j <;> norm_num [entry, Finsupp.update_apply, bases, adjacent, X]
  · intro i
    fin_cases i
    norm_num [entry, Finsupp.update_apply, bases, adjacent, V]
  · intro i j
    change Fin 8 at i
    fin_cases i <;> fin_cases j <;>
      norm_num [entry, Finsupp.update_apply, bases, adjacent] <;> rfl
  · constructor <;> norm_num [entry, Finsupp.update_apply, bases, adjacent,
      ParityKeys.adjacent, WinnerRAM.adjacent, ParityKeys.endpoint]

/-- At every prefix, offset 2 is absent from all three dictionaries.
Also the fourth ID and the fourth output row remain untouched. -/
theorem unused {v b : Mem} (h : Preserved bases X V rows (entry v) b) :
    b 295 = v 295 ∧ b 299 = v 299 ∧ b 303 = v 303 ∧ b 308 = v 308 ∧
    b 319 = v 319 ∧ b 320 = v 320 := by
  have absent : ∀ i, ParityKeys.keys rows i ≠ 2 := by
    rw [keys]
    change ∀ i : Fin 8, offsets i ≠ 2
    decide
  obtain ⟨last, winner, best⟩ := h.sparse.absent 2 (by decide) absent
  have tail := h.sparse.tail 3 (by rw [kept]; decide) (by decide)
  have tail₁ := h.tail 6 (by rw [kept]; decide) (by decide)
  have tail₂ := h.tail 7 (by rw [kept]; decide) (by decide)
  exact ⟨last.trans (untouched v 295 (by decide)), winner.trans (untouched v 299 (by decide)),
    best.trans (untouched v 303 (by decide)), tail.trans (untouched v 308 (by decide)),
    tail₁.trans (untouched v 319 (by decide)), tail₂.trans (untouched v 320 (by decide))⟩

theorem checked_words {v b : Mem} (r : Result v bases basis target X V rows b) :
    WordsAt b 285 [144,81,36,81,36,36,36,81] ∧ WordsAt b 305 [2,4,1] ∧
    WordsAt b 313 [-1,0,1,-1,-2,0] := by
  have score := r.output.values
  rw [values] at score
  have words := r.words
  rw [pairs] at words
  have dense := r.rows
  rw [representatives] at dense
  exact ⟨Edge.rowAt_iff_words.mp score, words, dense.words⟩

/-- Arbitrary code placement with an uninitialized score destination,
key table, dictionaries, ID stream, and dense destination. -/
theorem signed_placed {s : CPU} {P : Prog} (v : Mem) (mem : s.mem = entry v)
    (live : s.halted = false) (code : AtPC P s.pc (program s.pc)) :
    ∃ z k, Placed win bases basis target X V rows (s.pc+195) P s z k ∧
      z.pc = s.pc+195 ∧ z.mem 22 = 3 ∧ z.mem 220 = 3 ∧
      ParityKeys.readPairs bases.work z.mem = [(5,2),(6,4),(7,1)] ∧
      WordsAt z.mem 285 [144,81,36,81,36,36,36,81] ∧ WordsAt z.mem 305 [2,4,1] ∧
      WordsAt z.mem 313 [-1,0,1,-1,-2,0] ∧
      List.ofFn (Edge.tableView z.mem 313 3 2) = expected ∧
      ∀ j ≤ k, ∀ b ∈ (execute P j s).support,
        b.mem 295 = v 295 ∧ b.mem 299 = v 299 ∧ b.mem 303 = v 303 ∧ b.mem 308 = v 308 ∧
        b.mem 319 = v 319 ∧ b.mem 320 = v 320 := by
  have data : Input bases X V rows s.mem := mem.symm ▸ input v
  obtain ⟨z, k, h⟩ := placed layout data fit le_rfl scale live code le_rfl
  have r := h.result
  obtain ⟨a, b, c⟩ := checked_words r
  have count : z.mem 22 = 3 := by rw [r.rows.count, representatives]; rfl
  refine ⟨z, k, h, h.path.pc, count, ?_, r.pairs.trans pairs, a, b, c, ?_, ?_⟩
  · rw [r.count, representatives]; rfl
  · have view := r.view
    rw [count, representatives] at view
    exact view
  · intro j hj y hy
    exact unused (mem ▸ h.every j hj y hy)

#print axioms layout
#print axioms untouched
#print axioms input
#print axioms unused
#print axioms checked_words
#print axioms signed_placed

end CVPRelease.Represent.Test
