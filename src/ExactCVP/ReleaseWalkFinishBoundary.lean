import ExactCVP.ReleaseWalkFinishClock

/-!
# Physical boundary cases

The host enters at PC 2 and overwrites the status at PC 43. Scratch,
the old output and the transfer register can be chosen independently.
The tables are the singleton and asymmetric examples of the verifier.
-/

namespace CVPRelease.WalkFinish.Boundary

open WalkState CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm (Memory Program init run run_one constState step_const)
open LinftySVP.Algorithm.Structured
open VerifyBlock.Boundary (zeroBlock skew)

def program : Program := [.halt, .halt] ++ code 2 ++ [.const 250 (-1), .halt]

def wordAt (dirty : ℕ → ℤ) (N h : ℕ) (s : State) (i : ℕ) : ℤ :=
  if i = 210 then N
  else if i = 211 then 2
  else if i = 212 then 257
  else if i = 213 then 1000
  else if i = 214 then Nat.pow 2 (h+3)
  else if i = 215 then 0
  else if i = 240 then h
  else if i = 241 then s.level
  else if i = 242 then s.scale
  else if i = 243 then s.goal
  else if i = 244 then rhs 2 s.index
  else if i = 245 then s.old
  else if i = 246 then s.child
  else if i = 247 then s.index
  else if i = 248 then Verdict.word s.seen
  else if i = 249 then bestWord s.best
  else if i = 255 then s.phase.code
  else if i < 257 then dirty i
  else VerifyBlock.Boundary.wordAt dirty N none i

/-- The negative middle coordinate exercises signed magnitude billing. -/
def giant (n : ℕ) (i : ℕ) : ℤ :=
  let big : ℤ := Nat.pow 2 (4096+n)
  if i = 252 then -big else big

def abort : State := ⟨1, 2, 0, 0, 0, 0, false, none, .abort⟩

def finished (old v : ℕ) : State :=
  ⟨0, 1, old, 2*old+3, 3, 6, false, some v, .finish⟩

theorem valid_abort : abort.Valid 1 := by
  constructor <;> simp [abort]

theorem valid_finished {old v h : ℕ} (small : old + 3 ≤ 3 * 2^(h-1))
    (lo : 2*old ≤ v) (hi : v ≤ 2*old+3) : (finished old v).Valid h := by
  constructor <;> simp [finished, small, lo, hi]

noncomputable section

variable (dirty : ℕ → ℤ) (N h : ℕ) (s : State)

def memory : Memory :=
  Finsupp.onFinset (Finset.range 269)
    (fun i => if i < 269 then wordAt dirty N h s i else 0)
    (by
      intro i nz
      by_contra outside
      exact nz (ite_eq_right (mt Finset.mem_range.mpr outside)))

def caller : Machine := { init (memory dirty N h s) with pc := 2 }

theorem fixed : Fixed (caller dirty N h s).mem N 2 257 1000 h 0 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem cursor : s.At h 2 (caller dirty N h s).mem :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem unrestricted (i : ℕ)
    (free : (20 ≤ i ∧ i ≤ 59) ∨ (250 ≤ i ∧ i ≤ 253) ∨ i = 256) :
    (caller dirty N h s).mem i = dirty i := by
  change (if i < 269 then wordAt dirty N h s i else 0) = _
  rw [ite_eq_left (by omega), wordAt, ite_eq_left (show i < 257 by omega)]
  repeat' rw [ite_eq_right (by omega)]

theorem one : BlockABI.Encoded (caller dirty 1 1 s).mem 257 zeroBlock := by
  refine ⟨?_, ?_, ?_⟩ <;> intro i j <;>
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0] <;> rfl

theorem two : BlockABI.Encoded (caller dirty 2 4 s).mem 257 skew := by
  refine ⟨?_, ?_, ?_⟩ <;> intro i j <;> fin_cases i <;> fin_cases j <;> rfl

/-- The boundary is observed after exactly k ticks. One more tick
executes the caller's first instruction and destroys the tag. -/
def Demonstrates (z : Machine) (height k : ℕ) {n : ℕ} (answer : Option (Coord n)) : Prop :=
  ∃ t : Machine, Return program height 257 2 z t k ∧
    run program k z = PMF.pure t ∧ t.pc = 43 ∧ t.halted = false ∧
    (ResultWords.encode answer).At t.mem ∧ BlockABI.observe n t.mem = answer ∧
    ∃ u : Machine, run program (k+1) z = PMF.pure u ∧ u.mem 250 = -1

theorem test {n b : ℕ} {x : Block n} (hn : 0 < n) (fit : n ≤ 2) (hx : Fits x b)
    (enc : BlockABI.Encoded (caller dirty n b s).mem 257 x)
    (valid : s.Valid b) (stop : s.phase ≠ .ask) :
    Demonstrates (caller dirty n b s) b (ticks s.candidate (verify hn x s.candidate))
      (verify hn x s.candidate) := by
  obtain ⟨t, ret, after, resume⟩ := embedded [.halt,.halt] [.const 250 (-1),.halt]
    (z := caller dirty n b s) rfl hn fit (by decide) (by decide) hx
    (fixed ..) enc (cursor ..) valid stop rfl
  have fetch : program[t.pc]? = some (.const 250 (-1)) := after
  obtain ⟨words, _, read⟩ := ret.result hn (fixed ..) enc (cursor ..)
  exact ⟨t, ret, ret.run_eq, ret.next, ret.live, words, read, constState t 250 (-1),
    (resume 1).trans ((run_one ..).trans (step_const _ _ _ _ ret.live fetch)),
    by change (t.mem.update 250 (-1)) 250 = -1; simp⟩

/-- A valid stopped cursor can have level equal to the height. The
uniform move does not rely on reaching it from the initial state. -/
theorem abort_case :
    Demonstrates (caller dirty 1 1 abort) 1 13 (n := 1) none := by
  exact test dirty abort (by decide) (by decide) (height_spec zeroBlock)
    (one ..) valid_abort (by decide)

/-- Distinguish a supplied zero from an absent value even at radix one.
The nonzero candidate decodes to the same triple and fails verification. -/
theorem singleton_cases :
    Demonstrates (caller dirty 1 1 (finished 0 0)) 1 33 (n := 1) (some (0,0,0)) ∧
    Demonstrates (caller dirty 1 1 (finished 0 3)) 1 38 (n := 1) none := by
  exact ⟨test dirty _ (by decide) (by decide) (height_spec zeroBlock)
      (one ..) (valid_finished (by decide) (by decide) (by decide)) (by decide),
    test dirty _ (by decide) (by decide) (height_spec zeroBlock)
      (one ..) (valid_finished (by decide) (by decide) (by decide)) (by decide)⟩

/-- Seven decodes to three nonzero digits. The verifier rejects its
sum of ten. Twelve uses the asymmetric CA entry and must keep digit 1. -/
theorem skew_cases :
    decode (N := 2) (by decide) 7 = (1,1,1) ∧ value skew 0 (1,1,1) = 10 ∧
    Demonstrates (caller dirty 2 4 (finished 3 7)) 4 38 (n := 2) none ∧
    Demonstrates (caller dirty 2 4 (finished 5 12)) 4 33 (n := 2) (some (1,0,0)) := by
  exact ⟨rfl, rfl,
    test dirty _ (by decide) (by decide) (height_spec skew)
      (two ..) (valid_finished (by decide) (by decide) (by decide)) (by decide),
    test dirty _ (by decide) (by decide) (height_spec skew)
      (two ..) (valid_finished (by decide) (by decide) (by decide)) (by decide)⟩

theorem Demonstrates.zeros {z : Machine} {height k n : ℕ}
    (demo : Demonstrates z height k (n := n) none) :
    ∃ t, Adaptive.Move program writes (budget height 257 2 z.pc) z t ⟨k, t.time - z.time⟩ ∧
      t.pc = 43 ∧ t.mem 250 = 0 ∧ t.mem 251 = 0 ∧ t.mem 252 = 0 ∧ t.mem 253 = 0 := by
  obtain ⟨t, ret, _, pc, _, words, _⟩ := demo
  exact ⟨t, ret.move, pc, words.status, words.first, words.second, words.third⟩

/-- With arbitrarily large old words of both signs, abort and mismatch
both deliver four literal zeros under the same size-independent budgets. -/
theorem giant_failures (n : ℕ) :
    let a := caller (giant n) 1 1 abort
    let b := caller (giant n) 2 4 (finished 3 7)
    (∀ i, 250 ≤ i → i ≤ 253 → a.mem i = giant n i ∧ b.mem i = giant n i) ∧
    (∃ t, Adaptive.Move program writes (budget 1 257 2 2) a t ⟨13, t.time - a.time⟩ ∧
      t.pc = 43 ∧ t.mem 250 = 0 ∧ t.mem 251 = 0 ∧ t.mem 252 = 0 ∧ t.mem 253 = 0) ∧
    (∃ t, Adaptive.Move program writes (budget 4 257 2 2) b t ⟨38, t.time - b.time⟩ ∧
      t.pc = 43 ∧ t.mem 250 = 0 ∧ t.mem 251 = 0 ∧ t.mem 252 = 0 ∧ t.mem 253 = 0) := by
  intro a b
  exact ⟨fun i lo hi => ⟨unrestricted _ _ _ _ i (.inr (.inl ⟨lo,hi⟩)),
    unrestricted _ _ _ _ i (.inr (.inl ⟨lo,hi⟩))⟩,
    (abort_case (giant n)).zeros, (skew_cases (giant n)).2.2.1.zeros⟩

end

#print axioms program
#print axioms wordAt
#print axioms giant
#print axioms abort
#print axioms finished
#print axioms valid_abort
#print axioms valid_finished
#print axioms fixed
#print axioms cursor
#print axioms unrestricted
#print axioms one
#print axioms two
#print axioms test
#print axioms abort_case
#print axioms singleton_cases
#print axioms skew_cases
#print axioms Demonstrates.zeros
#print axioms giant_failures

end CVPRelease.WalkFinish.Boundary
