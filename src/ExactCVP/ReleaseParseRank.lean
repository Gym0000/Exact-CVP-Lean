import ExactCVP.ReleaseParsePlaced

/-!
# Optional postflight rank check

Register 12 is a read-only expected rank. Leave the framing flag and the
count intact and write their combined test to register 2. For flag b in
{0,1}, integer division of b by 1 + (count - rank)^2 implements the test.
The denominator is positive for all inputs.
-/

namespace CVPRelease.Parse

open LinftySVP.Algorithm (Program State Memory bits run space WellFormed bits_add_bound
  bits_sub_bound bits_mul_bound)
open LinftySVP.Algorithm.Structured (At SameOutside fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib.Compose
open CVPBase.Encoding
open CVPBase.IntegerStream (Slice)

/-- Five instructions. No control transfer, and no rank literal in the program. -/
def rankOps : Ops :=
  [.sub ⟨2, by decide⟩ ⟨11, by decide⟩ ⟨12, by decide⟩,
   .mul ⟨2, by decide⟩ ⟨2, by decide⟩ ⟨2, by decide⟩,
   .const ⟨3, by decide⟩ 1,
   .add ⟨2, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩,
   .ediv ⟨2, by decide⟩ ⟨9, by decide⟩ ⟨2, by decide⟩]

def rankText : Text := block rankOps

def checkedCode (e : ℕ) : Program :=
  code e ++ fragment ctl (lowered rankText) (e + 46)

theorem rank_clean : RSA.Machine.Primitives.coinFree (lowered rankText) = true := rfl

theorem checked_clean (e : ℕ) : (checkedCode e).all Pilot.Relay.oldClean = true := rfl

@[simp] theorem rank_size : (lowered rankText).size = 5 := rfl

@[simp] theorem checked_length (e : ℕ) : (checkedCode e).length = 51 := by
  simp [checkedCode]

def rankWidth (L n : ℕ) := 2 * (L.size + n.size + 1) + 1

def rankWindow (L n : ℕ) := window 30 (rankWidth L n)

/-- Includes the price of the check, even for an expected rank larger than L. -/
def checkedBudget (e F L n : ℕ) :=
  budget e F L + (1 + 3 * (max 30 (e + 51)).size +
    (rankWidth L n + (max 30 (e + 51)).size + 2 + 1)^2) * 5

variable {m : Memory} {L n c j a F : ℕ} {P : Program} {s t u : State}
  {xs tail : List Bool} {fs : List Signed}

theorem rank_block (num : m 11 = ↑c) (expected : m 12 = ↑n)
    (flag : m 9 = 0 ∨ m 9 = 1) (fit : c ≤ L) :
    Block (rankWindow L n) rankOps m {2, 3} := by
  let w := rankWindow L n
  have room : w.hi = 30 := rfl
  have width : w.width = 2 * (L.size + n.size + 1) + 1 := rfl
  have hc : bits (↑c : ℤ) ≤ L.size + n.size :=
    (Nat.size_le_size fit).trans (Nat.le_add_right ..)
  have hn : bits (↑n : ℤ) ≤ L.size + n.size := Nat.le_add_left ..
  have countBits : LinftySVP.Algorithm.addressBits c ≤ L.size + n.size := hc
  have rankBits : LinftySVP.Algorithm.addressBits n ≤ L.size + n.size := hn
  have hd := bits_sub_bound _ _ hc hn
  have hsq := bits_mul_bound ((c : ℤ) - n) ((c : ℤ) - n)
  have sq : bits (((c : ℤ) - n) * (c - n : ℤ)) ≤ 2 * (L.size + n.size + 1) := by omega
  have add := bits_add_bound _ _ sq
    (show bits 1 ≤ 2 * (L.size + n.size + 1) by change 1 ≤ _; omega)
  have hf : bits (m 9) ≤ 1 := by rcases flag with eq | eq <;> rw [eq] <;> decide
  have one : bits 1 = 1 := rfl
  have env : w.width ≤ (w.env 0).width := by simp [Window.env]; omega
  apply block_proof
  · change safeBlock w rankOps m
    simp [rankOps, safeBlock, safeOp, LinftySVP.Algorithm.Structured.Named.Op.lower,
      LinftySVP.Algorithm.Structured.Op.instruction, LinftySVP.Algorithm.Structured.Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, num, expected]
    (repeat' apply And.intro) <;> omega
  · simp [rankOps, writesIn, LinftySVP.Algorithm.Structured.Named.Op.lower,
      LinftySVP.Algorithm.Structured.Op.writeAddress]

theorem rank_value (num : m 11 = ↑c) (expected : m 12 = ↑n)
    (flag : m 9 = 0 ∨ m 9 = 1) :
    evalBlock rankOps m 2 = if c = n then m 9 else 0 := by
  have eval : evalBlock rankOps m 2 = m 9 / (((c : ℤ) - n) * (c - n : ℤ) + 1) := by
    simp [rankOps, evalBlock, LinftySVP.Algorithm.Structured.Named.Op.lower,
      LinftySVP.Algorithm.Structured.Op.eval, Finsupp.update_apply, num, expected]
  rw [eval]
  by_cases same : c = n
  · simp [same]
  rw [ite_eq_right same]
  have pos : 0 < ((c : ℤ) - n) * (c - n : ℤ) :=
    mul_self_pos.mpr (by omega)
  exact Int.ediv_eq_zero_of_lt (by omega) (by omega)

/-- The check alone can be placed after other callers with the same convention. -/
theorem rank_runs (num : m 11 = ↑c) (expected : m 12 = ↑n)
    (flag : m 9 = 0 ∨ m 9 = 1) (fit : c ≤ L) :
    Runs (rankWindow L n) rankText m 5 {2, 3}
      (fun v => v 2 = if c = n then m 9 else 0) :=
  (rank_block num expected flag fit).runs.result fun _ _ eq =>
    eq.symm ▸ rank_value num expected flag

/-- No record, tag, cursor or result register is destroyed by the check. -/
theorem Result.keep_rank (r : Result a xs fs tail m) (gap : 30 ≤ a)
    {v : Memory} (fr : SameOutside {2, 3} m v) : Result a xs fs tail v := by
  refine ⟨r.split, ⟨⟨(fr _ (by simp)).trans r.exit.last, (fr _ (by simp)).trans r.exit.out,
    (fr _ (by simp)).trans r.exit.one⟩, (fr _ (by simp)).trans r.exit.cursor,
    (fr _ (by simp)).trans r.exit.flag, (fr _ (by simp)).trans r.exit.count⟩,
    fun i => (fr _ (by simp; omega)).trans (r.table i),
    fun i hi => (fr _ (by simp; omega)).trans (r.source i hi)⟩

/-- Both stages of the placed call with the real intermediate state t.
The total flag in cell 2 also rejects a truncated suffix after n fields. -/
structure Checked (P : Program) (s : State) (a F n : ℕ) (xs : List Bool)
    (fs : List Signed) (tail : List Bool) (j : ℕ) (t u : State) : Prop
    extends Segment P s u (j + 5) fs.length where
  parser : Returned P s a xs fs tail j t
  test : Visit (rankWindow xs.length n) rankOps {2, 3} P t u
  pc : u.pc = s.pc + 51
  result : Result a xs fs tail u.mem
  expected : u.mem 12 = ↑n
  flag : u.mem 2 = if tail = [] ∧ fs.length = n then 1 else 0
  duration : j + 5 ≤ 13 * xs.length + 15
  time : u.time ≤ s.time + checkedBudget s.pc F xs.length n
  well : WellFormed u
  peak : u.peak ≤ max s.peak (space s.mem) + 2 * checkedBudget s.pc F xs.length n

theorem Returned.then_rank (h : Returned P s a xs fs tail j t)
    (place : At P (s.pc + 46) (fragment ctl (lowered rankText) (s.pc + 46)))
    (expected : s.mem 12 = ↑n) (gap : 30 ≤ a) (cap : a + xs.length ≤ F) :
    ∃ u, Checked P s a F n xs fs tail j t u := by
  have num := h.result.count
  have rank := (h.frame 12 (by simp)).trans expected
  have flag : t.mem 9 = 0 ∨ t.mem 9 = 1 := by rw [h.result.exit.flag]; split <;> simp
  have fit : fs.length ≤ xs.length := by have := h.result.split.count; omega
  rw [← h.pc] at place
  obtain ⟨u, hit⟩ := (rank_block num rank flag fit).visit h.live place
  have seg : Segment P t u 5 fs.length := by
    refine ⟨hit.span.run, hit.live, writePrefix_mono hit.writes ?_⟩
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [mem_writes]
    omega
  have full := h.toSegment.join seg
  have supp : u ∈ (run P 5 t).support := by rw [seg.law]; simp
  have second : u.time ≤ t.time + (rankWindow xs.length n).unit (t.pc + 5) * 5 := hit.span.time
  rw [h.pc, show s.pc + 46 + 5 = s.pc + 51 from rfl] at second
  have clock : u.time ≤ s.time + checkedBudget s.pc F xs.length n := by
    change u.time ≤ s.time + (budget s.pc F xs.length +
      (rankWindow xs.length n).unit (s.pc + 51) * 5)
    have := (h.bounds cap).1
    omega
  have peak := LinftySVP.Algorithm.peak_le_initial_plus_twice_elapsed P 5 t u h.well supp
  have mono := (FasterSVP.RAM.run_mono P 5 t u supp).1
  have support : t ∈ (run P j s).support := by rw [h.law]; simp
  have first := (FasterSVP.RAM.run_mono P j s t support).1
  refine ⟨u, full, h, hit, ?_, h.result.keep_rank gap hit.frame,
    (hit.frame _ (by simp)).trans rank, ?_, by have := h.duration; omega,
    clock, Input.run_wellFormed h.well supp, by have := h.peak; omega⟩
  · have pc : u.pc = t.pc + 5 := hit.pc
    rw [pc, h.pc]
  · rw [hit.mem, rank_value num rank flag, h.result.exit.flag]
    by_cases eq : fs.length = n <;> simp [eq]

theorem Checked.accept_iff (h : Checked P s a F n xs fs tail j t u) :
    u.mem 2 = 1 ↔ ∃ gs, xs = pack gs ∧ gs.length = n := by
  rw [h.flag]
  constructor
  · intro ok
    split at ok
    · rename_i yes
      exact ⟨fs, by simpa [yes.1] using h.result.split.wire, yes.2⟩
    · contradiction
  · rintro ⟨gs, eq, rank⟩
    obtain ⟨same, empty⟩ := h.result.split.unique (gs := gs) (ys := [])
      ⟨by simpa using eq, Or.inl rfl⟩
    rw [ite_eq_left ⟨empty, by rw [same, rank]⟩]

theorem Checked.resume (h : Checked P s a F n xs fs tail j t u) (fuel : ℕ) :
    run P (j + 5 + fuel) s = run P fuel u := Input.continue_run h.law fuel

/-- Complete optional variant from arbitrary tags. The expected rank is the
only additional register premise. All writes stay in the original footprint. -/
theorem checked_run (place : At P s.pc (checkedCode s.pc)) (live : s.halted = false)
    (src : Source s.mem a L F) (expected : s.mem 12 = ↑n) :
    let xs := read s.mem a L
    ∃ fs tail j t u, Checked P s a F n xs fs tail j t u ∧
      (u.mem 2 = 1 ↔ ∃ gs, xs = pack gs ∧ gs.length = n) ∧
      SameOutside (writes fs.length) s.mem u.mem ∧
      ∀ fuel, run P (j + 5 + fuel) s = run P fuel u := by
  intro xs
  unfold checkedCode at place
  have right := place.right
  rw [code_length] at right
  obtain ⟨fs, tail, j, t, h, _⟩ := all_inputs place.left live src
  have cap : a + (read s.mem a L).length ≤ F := by rw [read_length]; exact src.cap
  obtain ⟨u, done⟩ := h.then_rank right expected (by have := src.gap; omega) cap
  exact ⟨fs, tail, j, t, u, done, done.accept_iff, done.toSegment.frame, done.resume⟩

end CVPRelease.Parse

#print axioms CVPRelease.Parse.rankText
#print axioms CVPRelease.Parse.checkedCode
#print axioms CVPRelease.Parse.rank_runs
#print axioms CVPRelease.Parse.Returned.then_rank
#print axioms CVPRelease.Parse.Checked.accept_iff
#print axioms CVPRelease.Parse.checked_run
