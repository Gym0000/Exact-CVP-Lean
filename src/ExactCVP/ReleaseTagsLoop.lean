import ExactCVP.ReleaseTagsChecks

/-!
# Descending scan with no early exit

The loop processes all remaining cells, including after a failed tag.
The previous quotient matters only at counter zero. It comes from the
first payload cell for nonempty inputs and the initialized zero otherwise.
-/

namespace CVPRelease.Tags

open Guest
open LinftySVP.Algorithm (Program Memory State bits addressBits)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Algorithm.Structured (testState testState_pc)
open RSA.RAM.Lib.Compose

variable {out pc n : ℕ} {g : Memory} {a z : ℤ} {P : Program} {s : State}

/-- Positions are numbered from one as in the guest. -/
def AllTags (g : Memory) (n : ℕ) : Prop := ∀ i < n, IsTag (g (i+1))

def Accepts (g : Memory) (n : ℕ) (auth : ℤ) : Prop :=
  auth = 1 ∧ 0 < n ∧ g 1 = 2 ∧ AllTags g n

def remaining (g : Memory) (n : ℕ) (a z : ℤ) : Prop :=
  a = 1 ∧ (if n = 0 then z else g 1) = 2 ∧ AllTags g n

theorem remaining_start (g : Memory) (n : ℕ) (a : ℤ) :
    remaining g n a 0 ↔ Accepts g n a := by
  cases n <;> simp [remaining, Accepts]

theorem remaining_step (g : Memory) (n : ℕ) (ha : IsBit a) (z : ℤ) :
    remaining g n (keep a (g (n+1))) (g (n+1)) ↔ remaining g (n+1) a z := by
  have mark : (if n = 0 then g (n+1) else g 1) = g 1 := by
    split <;> simp_all
  have all : AllTags g (n+1) ↔ AllTags g n ∧ IsTag (g (n+1)) := by
    constructor
    · exact fun h => ⟨fun i hi => h i (by omega), h n (by omega)⟩
    · rintro ⟨h, k⟩ i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
      · exact h i lt
      · exact k
  rw [remaining, remaining, (keep_spec ha _).2, mark, ite_eq_right (Nat.succ_ne_zero _), all]
  tauto

def cells (out : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => (out+(n+1)) :: cells out n

def roundCost (out pc n : ℕ) (a z : ℤ) : ℕ :=
  9 + addressBits (pc+10) + addressBits (n+1) + fetchCost out n z + checkCost a z +
    (9 + addressBits (pc+8) + 1)

def exitCost (pc : ℕ) (a z : ℤ) : ℕ :=
  9 + addressBits (pc+10) + 0 + (9 + addressBits (pc+19) + 1) + finishCost a z

def loopCost (out pc : ℕ) (g : Memory) : ℕ → ℤ → ℤ → ℕ
  | 0, a, z => exitCost pc a z
  | n+1, a, _ => roundCost out pc n a (g (n+1)) +
      loopCost out pc g n (keep a (g (n+1))) (g (n+1))

def loopSteps (n : ℕ) := 10*n + 5

theorem run_exit (pl : Layout P pc) (live : s.halted = false) (start : s.pc = pc+8)
    (low : 240 ≤ out) (c : Constants s.mem) (len : s.mem 228 = 0)
    (acc : s.mem 225 = a) (last : s.mem 229 = sign z) :
    ∃ t, Export.Trip out P s t 5 (exitCost pc a z) work [] ∧ t.pc = pc+22 ∧
      t.mem 225 = finish a z := by
  let u := testState 228 (pc+10) s
  have first : Export.Trip out P s u 1 (9 + addressBits (pc+10) + 0) work [] :=
    Export.jump (by omega) live (by rw [start]; exact pl.test) len
  have up : u.pc = pc+9 := by simp [u, testState_pc, len, start]
  let v := testState 230 (pc+19) u
  have one : u.mem 230 = 1 := c.one
  have second : Export.Trip out P u v 1 (9 + addressBits (pc+19) + 1) work [] :=
    Export.jump (by omega) first.live (by rw [up]; exact pl.exit) one
  have vp : v.pc = pc+19 := by simp [v, testState_pc, one]
  obtain ⟨t, tail, stop, result⟩ := run_finish pl second.live vp low c acc last
  exact ⟨t, (first.join second).join tail, stop, result⟩

theorem run_round (pl : Layout P pc) (live : s.halted = false) (start : s.pc = pc+8)
    (buf : Buffer out (n+1) g s.mem) (c : Constants s.mem)
    (len : s.mem 228 = ↑(n+1 : ℕ)) (acc : s.mem 225 = a) :
    ∃ t, Export.Trip out P s t 10 (roundCost out pc n a (g (n+1))) work [out+(n+1)] ∧
      t.pc = pc+8 ∧ t.mem 228 = ↑n ∧ t.mem 225 = keep a (g (n+1)) ∧
      t.mem 229 = sign (g (n+1)) := by
  have low := buf.low
  let u := testState 228 (pc+10) s
  have first : Export.Trip out P s u 1 (9 + addressBits (pc+10) + addressBits (n+1)) work [] :=
    Export.jump (by omega) live (by rw [start]; exact pl.test) len
  have up : u.pc = pc+10 := by
    rw [show u = testState 228 (pc+10) s from rfl, testState_pc, len, ite_eq_left (by omega)]
  obtain ⟨v, fetch, vp, count, tag, saved⟩ := run_fetch pl first.live up buf c len
  have vc := c.preserve fetch.frame
  obtain ⟨w, check, wp, next, mark, left⟩ :=
    run_check pl fetch.live vp low vc (saved.trans acc) tag
  have one := (vc.preserve check.frame).one
  have back : Export.Trip out P w (testState 230 (pc+8) w) 1 (9 + addressBits (pc+8) + 1)
      work [] := Export.jump (by omega) check.live (by rw [wp]; exact pl.back) one
  exact ⟨_, ((first.join fetch).join check).join back, by simp [testState_pc, one],
    left.trans count, next, mark⟩

theorem run_loop (pl : Layout P pc) (live : s.halted = false) (start : s.pc = pc+8)
    (buf : Buffer out n g s.mem) (c : Constants s.mem)
    (len : s.mem 228 = ↑n) (acc : s.mem 225 = a) (ha : IsBit a) (last : s.mem 229 = sign z) :
    ∃ t, Export.Trip out P s t (loopSteps n) (loopCost out pc g n a z) work (cells out n) ∧
      t.pc = pc+22 ∧ Reports (t.mem 225) (remaining g n a z) := by
  induction n generalizing s a z with
  | zero =>
    obtain ⟨t, path, stop, result⟩ := run_exit pl live start buf.low c len acc last
    refine ⟨t, path, stop, ?_⟩
    rw [result]
    simpa only [remaining, ite_true, AllTags, Nat.not_lt_zero, IsEmpty.forall_iff, implies_true,
      and_true] using finish_spec ha z
  | succ n ih =>
    obtain ⟨v, head, back, left, val, mark⟩ := run_round pl live start buf c len acc
    have next := buf.preserve (Nat.le_succ n) (head.enlarge work_sub).frame
    obtain ⟨t, tail, stop, ok⟩ :=
      ih head.live back next (c.preserve head.frame) left val (keep_spec ha _).1 mark
    rw [Reports, remaining_step g n ha z] at ok
    rw [show loopSteps (n+1) = 10 + loopSteps n by unfold loopSteps; omega, loopCost, cells]
    exact ⟨t, head.join tail, stop, ok⟩

def steps (n : ℕ) := 8 + loopSteps n
def bill (out pc n : ℕ) (g : Memory) (a : ℤ) :=
  setupCost out n a + loopCost out pc g n a 0

/-- No validity, support, width, or initialization assumption on guest words. -/
theorem run_physical (pl : Placed P pc (code pc)) (live : s.halted = false) (start : s.pc = pc)
    (buf : Buffer out n g s.mem) (header : s.mem out = (n : ℤ)) (ha : IsBit (s.mem 224)) :
    ∃ t, Export.Trip out P s t (steps n) (bill out pc n g (s.mem 224)) writes (out :: cells out n) ∧
      t.pc = pc + (code pc).length ∧ Reports (t.mem 225) (Accepts g n (s.mem 224)) ∧
      t.mem 226 = ↑(out+2 : ℕ) ∧ t.mem 227 = (n : ℤ) - 1 := by
  have l := layout pl
  obtain ⟨v, setup, vp, c, len, acc, last, ptr, size⟩ := run_setup l live start buf header
  obtain ⟨t, loop, stop, ok⟩ :=
    run_loop l setup.live vp (buf.preserve le_rfl setup.frame) c len acc ha last
  rw [Reports, remaining_start] at ok
  exact ⟨t, setup.join (loop.enlarge work_sub), stop, ok,
    (loop.frame _ (by simp [work])).trans ptr, (loop.frame _ (by simp [work])).trans size⟩

#print axioms run_physical

end CVPRelease.Tags
