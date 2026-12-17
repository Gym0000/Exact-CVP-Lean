import ExactCVP.ReleaseParseAnswer

/-!
# Boundary instances

These are consequences of the placed run theorems, including a concrete
nonzero entry with a random continuation and arbitrary old words. None
requires executable evaluation of a PMF.
-/

namespace CVPRelease.Parse.Boundary

open LinftySVP.Algorithm (Program Memory State run)
open LinftySVP.Algorithm.Structured (At SameOutside)
open CVPBase.Encoding
open CVPBase.IntegerStream (Slice)
open CVPBase.IntegerInput (observe)

variable {P : Program} {s : State} {a : ℕ}

/-- A lone delimiter or a lone unary one cannot produce a record. -/
theorem singleton (b : Bool) (place : At P s.pc (code s.pc)) (live : s.halted = false)
    (ptr : s.mem 1 = ↑a) (len : s.mem 0 = 1) (cell : s.mem a = if b then 2 else 1)
    (gap : 31 ≤ a) :
    ∃ j t, Returned P s a [b] [] [b] j t ∧ j = 14 ∧ t.mem 9 = 0 ∧ t.mem 11 = 0 ∧
      t.mem 1 = ↑a ∧ t.mem 30 = s.mem 30 ∧ observe t.mem = [] := by
  have raw : Slice s.mem a [b] := by
    intro i hi
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    exact cell
  have bad : Truncated [b] := ⟨by simp, 0, [b], rfl, by simp, by simp⟩
  obtain ⟨j, t, h, no, count, out, cur, keep⟩ := truncated_run (fs := []) (xs := [b]) place live
    ptr len raw gap (F := a + 1) le_rfl rfl bad
  exact ⟨j, t, h, by simpa using h.steps_formula, no, count, by simpa using cur, keep _ le_rfl, out⟩

/-- The minimal empty-slice placement at a = F = 30. The true marker at
29 is the complete rank-zero reply. No table cell can be written. -/
theorem rank_zero (place : At P s.pc (code s.pc)) (live : s.halted = false)
    (ptr : s.mem 1 = 30) (len : s.mem 0 = 0) (marker : s.mem 29 = 2) :
    ∃ j t, run P j s = PMF.pure t ∧ t.halted = false ∧ j = 10 ∧
      t.mem 9 = 1 ∧ t.mem 11 = 0 ∧ t.mem 29 = 2 ∧ t.mem 30 = s.mem 30 ∧
      SameOutside (Finset.range 12) s.mem t.mem := by
  let z : Spec.Coeff 0 := 0
  have zero : payload z = [] := by rw [payload, Wire.answer_zero]; rfl
  have tags : Slice s.mem 29 (Spec.answer z) := by
    rw [Wire.answer_zero]
    intro i hi
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    exact marker
  obtain ⟨j, t, h, out, kept, _⟩ := answer_after_marker place live ptr
    (z := z) (b := 29) (F := 30) (by rw [zero]; exact len) tags
    (by rw [zero]; decide) (by rw [Wire.answer_zero]; decide)
  have fr : SameOutside (Finset.range 12) s.mem t.mem := by simpa [writes] using h.frame
  have empty := List.eq_nil_of_length_eq_zero (fields_length z)
  have fuel : j = 10 := by rw [h.exact_steps, empty]; rfl
  exact ⟨j, t, h.law, h.live, fuel, out.success, out.count,
    kept, fr _ (by simp), fr⟩

/-- Both a redundant leading zero and a sign on zero are valid framing.
The expected rank is deliberately wrong. -/
theorem wrong_rank (place : At P s.pc (checkedCode s.pc)) (live : s.halted = false)
    (ptr : s.mem 1 = ↑a) (len : s.mem 0 = 8) (gap : 38 ≤ a)
    (raw : Slice s.mem a [true, true, false, false, true, true, false, true])
    (rank : s.mem 12 = 3) :
    ∃ j t u, run P j s = PMF.pure t ∧ run P (j + 5) s = PMF.pure u ∧ t.mem 9 = 1 ∧ u.mem 9 = 1 ∧
      u.mem 11 = 2 ∧ u.mem 30 = -1 ∧ u.mem 31 = 0 ∧ u.mem 2 = 0 ∧
      u.mem 32 = s.mem 32 ∧ u.mem 12 = 3 := by
  let fs : List Signed := [⟨[false, true], true⟩, ⟨[], true⟩]
  have fr : Framing [true, true, false, false, true, true, false, true] fs [] :=
    ⟨rfl, Or.inl rfl⟩
  unfold checkedCode at place
  have right := place.right
  rw [code_length] at right
  obtain ⟨j, t, h⟩ := framed_run (xs := [true, true, false, false, true, true, false, true])
    place.left live ptr len raw
    (by change 30 + 2 ≤ a; omega) (F := a + 8) le_rfl fr
  obtain ⟨u, done⟩ := h.then_rank right (n := 3) rank (by omega) (F := a + 8) le_rfl
  exact ⟨j, t, u, h.law, done.law, h.result.exit.flag, done.result.exit.flag, done.result.count,
    (done.result.field 0 (by decide)).1, (done.result.field 1 (by decide)).1,
    done.flag, done.toSegment.frame 32 (by rw [mem_writes]; decide), done.expected⟩

/-- An odd partial field, missing only its sign, still fails. -/
theorem missing_sign : Truncated [true, false, true] :=
  ⟨by decide, 1, [false, true], rfl, by decide, by decide⟩

/-- The second record has width two and neither the second digit nor a sign. -/
def sample : List Bool := [false, true, true, true, false, false]

def partialBits : List Bool := [true, true, false, false]

def signedZero : Signed := ⟨[], true⟩

theorem short : Truncated partialBits :=
  ⟨by decide, 2, [false, false], rfl, by decide, by decide⟩

theorem sample_split : Framing sample [signedZero] partialBits := ⟨rfl, Or.inr short⟩

/-- A random instruction follows the check. No part of this suffix should run. -/
def host : Program := [.halt] ++ (checkedCode 1 ++ [.randBit 29])

theorem host_at : At host 1 (checkedCode 1) := by
  unfold host
  exact (At.self host).right.left

/-- Ordinary dirty incoming memory, including arbitrary words outside F.
The first output word will be erased by signed zero. -/
noncomputable def dirty (old unused bank : ℤ) : Memory :=
  let m : Memory := 0
  let m := ((m.update 0 6).update 1 36).update 12 1
  let m := ((m.update 29 bank).update 30 old).update 31 unused
  let m := ((m.update 36 1).update 37 2).update 38 2
  let m := ((m.update 39 2).update 40 1).update 41 1
  (m.update 42 bank).update 256 unused

noncomputable def incoming (old unused bank : ℤ) : State :=
  ⟨1, dirty old unused bank, false, 113, 0⟩

private theorem dirty_data (old unused bank : ℤ) :
    let m := dirty old unused bank
    m 0 = 6 ∧ m 1 = 36 ∧ m 12 = 1 ∧ m 29 = bank ∧ m 30 = old ∧
    m 31 = unused ∧ m 42 = bank ∧ m 256 = unused ∧ Slice m 36 sample := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [dirty, Finsupp.update_apply]
  intro i hi
  change i < 6 at hi
  interval_cases i <;> simp [sample, Finsupp.update_apply]

/-- Nonzero entry, stale peak, dirty unused destination, equality in both
address bounds, and a rank equal to the committed count on a failure. -/
theorem dirty_truncation (old unused bank : ℤ) :
    let s := incoming old unused bank
    ∃ j u, run host (j + 5) s = PMF.pure u ∧ u.pc = 52 ∧ u.halted = false ∧
      j + 5 = 65 ∧ u.time ≤ 113 + checkedBudget 1 42 6 1 ∧
      u.mem 9 = 0 ∧ u.mem 2 = 0 ∧ u.mem 11 = 1 ∧ u.mem 1 = 40 ∧
      u.mem 30 = 0 ∧ u.mem 31 = unused ∧ u.mem 29 = bank ∧
      u.mem 42 = bank ∧ u.mem 256 = unused ∧
      ∀ fuel, run host (j + 5 + fuel) s = run host fuel u := by
  intro s
  obtain ⟨len, ptr, rank, gap, _, next, high, control, raw⟩ := dirty_data old unused bank
  have place := host_at
  unfold checkedCode at place
  have right := place.right
  rw [code_length] at right
  obtain ⟨j, t, h⟩ := framed_run (xs := sample) (s := s) (a := 36) (F := 42) place.left rfl ptr len raw
    (by decide) (by decide) sample_split
  obtain ⟨u, done⟩ := h.then_rank (n := 1) (F := 42) right rank (by decide) (by decide)
  have keep := done.toSegment.frame
  exact ⟨j, u, done.law, done.pc, done.live, by rw [h.exact_steps]; rfl, done.time, done.result.exit.flag,
    done.flag, done.result.count, done.result.exit.cursor, (done.result.field 0 (by decide)).1,
    (keep 31 (by rw [mem_writes]; decide)).trans next,
    (keep 29 (by rw [mem_writes]; decide)).trans gap,
    (keep 42 (by rw [mem_writes]; decide)).trans high,
    (keep 256 (by rw [mem_writes]; decide)).trans control, done.resume⟩

/-- The structured reader can put the output immediately after the source.
It consumes the same bad bits, keeping the table tail dirty and protected. -/
theorem dynamic_after (place : At P s.pc (Dynamic.image s.pc)) (live : s.halted = false)
    (ptr : s.mem 1 = 257) (len : s.mem 0 = 6) (dst : s.mem 7 = 263)
    (raw : Slice s.mem 257 sample) :
    ∃ j t, run P j s = PMF.pure t ∧ t.halted = false ∧ j ≤ 141 ∧
      t.mem 9 = 0 ∧ t.mem 11 = 1 ∧ t.mem 1 = 263 ∧ t.mem 263 = 0 ∧
      t.mem 264 = s.mem 264 ∧ t.mem 269 = s.mem 269 ∧ Slice t.mem 257 sample := by
  have layout : Dynamic.Layout 263 257 sample.length 269 :=
    ⟨by decide, le_rfl, by decide, by decide, Or.inr le_rfl⟩
  obtain ⟨j, t, hosts⟩ := Dynamic.uniform live layout ptr len dst raw sample_split
  have h := hosts P place
  exact ⟨j, t, h.law, h.live, h.duration, h.result.flag, h.result.count, h.result.endPos,
    (h.result.field 0 (by decide)).1, h.protected layout _ (Or.inl le_rfl),
    h.protected layout _ (Or.inr le_rfl), h.result.source⟩

/-- The same negative coefficient occurs twice, separated by a positive one. -/
def tuple : Spec.Coeff 4 := fun i => if i.val = 0 then 0 else if i.val = 2 then 5 else -7

theorem tuple_length : (payload tuple).length = 26 := by
  rw [payload_length, Fin.sum_univ_four]
  decide

/-- Canonical acceptance, with the smallest allowed gap and an exact price
in instructions. The four widths are zero, three, three and three. -/
theorem mixed (place : At P s.pc (checkedCode s.pc)) (live : s.halted = false)
    (ptr : s.mem 1 = 56) (len : s.mem 0 = 26) (rank : s.mem 12 = 4)
    (raw : Slice s.mem 56 (payload tuple)) :
    ∃ u, run P 290 s = PMF.pure u ∧ u.pc = s.pc + 51 ∧ u.halted = false ∧
      u.mem 2 = 1 ∧ u.mem 9 = 1 ∧ u.mem 11 = 4 ∧ observe u.mem = [0, -7, 5, -7] ∧
      (List.ofFn fun i : Fin 4 => LinftySVP.Algorithm.bits (u.mem (30 + i.val))) =
        [0, 3, 3, 3] ∧ u.mem 34 = s.mem 34 := by
  obtain ⟨j, t, u, h, out, flag, frame⟩ := checked_answer_placed (a := 56) (F := 82)
    (r := 4) (z := tuple) place live ptr (by rw [tuple_length]; exact len) raw
    (by rw [tuple_length]) (by rw [tuple_length]) rank
  have fuel : j + 5 = 290 := by
    rw [h.parser.steps_formula]
    simp [fields, List.ofFn_succ, tuple]
    decide
  refine ⟨u, fuel ▸ h.law, h.pc, h.live, flag, out.success, out.count, ?_, ?_,
    frame 34 (by rw [mem_writes]; decide)⟩
  · rw [out.observed]
    rfl
  · simp only [out.width, Signed.digits_length]
    decide

end CVPRelease.Parse.Boundary

#print axioms CVPRelease.Parse.Boundary.host
#print axioms CVPRelease.Parse.Boundary.singleton
#print axioms CVPRelease.Parse.Boundary.rank_zero
#print axioms CVPRelease.Parse.Boundary.wrong_rank
#print axioms CVPRelease.Parse.Boundary.dirty_truncation
#print axioms CVPRelease.Parse.Boundary.dynamic_after
#print axioms CVPRelease.Parse.Boundary.mixed
