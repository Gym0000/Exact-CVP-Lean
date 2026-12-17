import ExactCVP.ReleaseWalkInitPrices

/-!
# Two rows, opposite interval order and a nonunit initial divisor

The encoded tables contribute the three nonzero base-two label digits.
The tape starts at 258, the first data cell follows its last tag, and
the bank starts immediately after the last data cell. Both the placement
and the word in the future header register are arbitrary.
-/

namespace CVPRelease.WalkInit.Pair

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum

def A : Edge 2 := fun _ _ => -5
def B : Edge 2 := fun _ _ => 3
def C : Edge 2 := fun _ _ => -7

def words (p i : ℕ) : ℤ :=
  if i = 200 then 258 else if i = 204 then p else
  if i = 210 then 2 else if i = 211 then 4 else
  if i = 212 then 284 else if i = 213 then 300 else
  if i = 214 then 64 else if i = 220 then 296 else
  if i = 240 then 3 else if i < 284 then -13 else
  if i < 286 then 0 else if i < 288 then 4 else
  if i < 290 then 0 else if i < 292 then 2 else
  if i < 294 then 0 else 1

noncomputable def memory (p : ℕ) : Memory :=
  Finsupp.onFinset (Finset.range 296) (fun i => if i < 296 then words p i else 0)
    (by intro i hi; simp only [Finset.mem_range]; by_contra bad; simp [bad] at hi)

noncomputable def start (p pc : ℕ) : State := { init (memory p) with pc := pc }

theorem dimensions :
    height (encode A B C) = 3 ∧ padSize 2 3 = 4 ∧ Walk.multiplierBits 2 3 = 26 ∧
    ticks 2 3 = 513 ∧ Vote.repetitions (Signed.precision 3) = 224 :=
  ⟨rfl, rfl, rfl, by decide, rfl⟩

theorem encoded (p : ℕ) : BlockABI.Encoded (memory p) 284 (encode A B C) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro i j <;> fin_cases i <;> fin_cases j <;> rfl

theorem resident (p : ℕ) : Input (memory p) (encode A B C) 284 300 258 p 296 := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, encoded p, ?_, by decide, by decide,
    by rw [dimensions.1]; decide, Or.inr (by rw [dimensions.1]; decide)⟩
  intro i hi
  change (if i < 296 then words p i else 0) = 0
  rw [ite_eq_right (by omega)]

/-- All 26-bit words, at all placements. The three nonzero rows survive
even if register 204 carries a word much wider than the bank address. -/
theorem run_pair (p pc : ℕ) (r : Fin (2^26)) :
    ∃ z ∈ (run (isolated pc) 513 (start p pc)).support,
      z.pc = pc+82 ∧ z.halted = false ∧ z.mem 215 = (r.val : ℤ) ∧
      z.mem 241 = 2 ∧ z.mem 242 = 4 ∧ z.mem 244 = 0 ∧ z.mem 255 = 0 ∧
      z.mem 218 = 224 ∧ z.mem 219 = (p : ℤ) ∧ z.mem 204 = (p : ℤ) ∧
      z.mem 286 = 4 ∧ z.mem 290 = 2 ∧ z.mem 294 = 1 ∧
      p.size + (pc+9).size ≤ z.time ∧ Guest.Clean 296 z.mem := by
  obtain ⟨ret, e⟩ := WalkInit.execute (s := start p pc) (resident p) rfl (isolated_at pc)
  have done := e.returned r
  have a := done.post
  have tables := a.input.encoded
  exact ⟨ret r, e.call.physical (TapeRAM.numberLaw_mem r), done.pc, done.live, a.word,
    a.cursor.level, a.cursor.scale, a.cursor.test, a.cursor.phase, a.rounds, a.wire, a.input.header,
    tables.1 1 0, tables.2.1 1 0, tables.2.2 1 0,
    by simpa only [show (start p pc).time = 0 from rfl, show (start p pc).pc = pc from rfl,
      zero_add] using (e.clock_range r).1,
    a.input.clean⟩

#print axioms dimensions
#print axioms resident
#print axioms run_pair

end CVPRelease.WalkInit.Pair
