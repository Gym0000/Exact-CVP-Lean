import ExactCVP.ReleaseScoreFoldStep

/-! # Variable-cost iterations of the physical loop -/

namespace CVPRelease.ScoreFold

open LinftySVP.Algorithm (Memory Program State bits run)
open LinftySVP.Algorithm.Structured (At fragment SameOutside testState testState_pc Op
  transfer transfer_mem transfer_pc run_transfer)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (Fits FitsTable RowAt TableAt ExactRun Observed Log rowView)
open ScoreRAM
open Spec (Basis Coeff)
open CVPBase.Distance (key squared denominator)

variable {m n w p q H L : ℕ} {W : Window} {s u y : Memory}
  {B : Basis m n} {t : Fin m → ℚ} {a c : Reply n} {x z : Row n}
variable {d k j : ℕ} {xs : List (Reply n)} {l r : Log}

theorem trace_done (room : 256 < W.hi) (zero : s 221 = 0) :
    Traced W loopText s (s.update ctl 1) 3 clientWrites [none,none,none] := by
  have off : ¬ 0 < s 221 := by omega
  have wide : bits (s 221) ≤ (W.env 0).width := by rw [zero]; exact Nat.zero_le _
  have ctrl : ctl ∈ clientWrites := by decide
  refine ⟨⟨Steps.whileDone (r := ⟨221, by decide⟩) off room wide,
    (SameOutside.refl _ _).update ctrl 1, prefixIn_whileDone off ctrl⟩, rfl, ?_⟩
  intro P v mem live code
  have placed : At P v.pc (fragment ctl (.whilePos 221 (lowered stepText)) v.pc) := code
  obtain ⟨head, exitAt, _, _⟩ := placed.whileParts
  let x := testState 221 (v.pc+3) v
  have pc : x.pc = v.pc+1 := by simp [x, testState_pc, mem, off]
  have exitCode : At P x.pc [.const ctl 1, .jmpPos ctl (v.pc + (lowered stepText).size + 5)] :=
    pc.symm ▸ exitAt
  exact (Chunks.Follows.jump head).append (test_run live head)
    (Chunks.Follows.transfer (s := x) rfl exitCode)

/-- The next execution starts at the actual state after the back edge.
Both subpaths can have arbitrary, different lengths. -/
theorem trace_more (room : 256 < W.hi) (on : 0 < s 221)
    (wide : bits (s 221) ≤ (W.env 0).width)
    (step : Traced W stepText s u k clientWrites l)
    (rest : Traced W loopText (u.update ctl 1) y j clientWrites r) :
    Traced W loopText s y (1+k+2+j) clientWrites ([none] ++ (l ++ ([none,none] ++ r))) := by
  have ctrl : ctl ∈ clientWrites := by decide
  refine ⟨⟨Steps.whileMore (r := ⟨221, by decide⟩) on room wide step.steps rest.steps,
    (step.frame.update ctrl 1).trans rest.frame,
    prefixIn_whileMore on ctrl step.steps step.writes rest.writes⟩, ?_, ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil, step.length, rest.length]
    omega
  intro P v mem live code
  have placed : At P v.pc (fragment ctl (.whilePos 221 (lowered stepText)) v.pc) := code
  obtain ⟨head, _, atBody, atBack⟩ := placed.whileParts
  let x := testState 221 (v.pc+3) v
  have pc : x.pc = v.pc+3 := by simp [x, testState_pc, mem, on]
  have bodyCode : At P x.pc (fragment ctl (lowered stepText) x.pc) := pc.symm ▸ atBody
  have middle := step.accesses P x mem rfl bodyCode
  obtain ⟨a, am, apc, running, spans⟩ := step.steps x mem
  have backCode : At P a.pc [.const ctl 1, .jmpPos ctl v.pc] := by
    rw [apc, pc]
    exact atBack
  let z := transfer ctl v.pc a
  have zmem : z.mem = u.update ctl 1 := by rw [transfer_mem, am]
  have zpc : z.pc = v.pc := transfer_pc ..
  have later := rest.accesses P z zmem rfl (zpc.symm ▸ code)
  have tail := (Chunks.Follows.transfer (running rfl) backCode).append
    (run_transfer P ctl v.pc a (running rfl) backCode) later
  have bodyRun : run P l.length x = PMF.pure a := by
    rw [step.length]
    exact (spans P rfl bodyCode _ le_rfl).run
  exact (Chunks.Follows.jump head).append (test_run live head) (middle.append bodyRun tail)

/-- Number of scalar calls for the remaining descriptors. -/
def presentCount : List (Reply n) → ℕ
  | [] => 0
  | none :: xs => presentCount xs
  | some _ :: xs => presentCount xs + 1

theorem presentCount_eq (xs : List (Reply n)) :
    presentCount xs = ((replies xs).filterMap id).length := by
  induction xs with
  | nil => rfl
  | cons c xs ih =>
    cases c <;> simp [presentCount, replies, value, ih]

/-- All iterations pay thirteen ticks including loop control. A present
one also pays for scoring and two further ticks. Filling an empty cache
costs a single additional tick at most once in the entire loop. -/
def loopTicks (m : ℕ) (a : Reply n) (xs : List (Reply n)) : ℕ :=
  3 + 13*xs.length + (scoreTicks m n + 2)*presentCount xs +
    (if a.isSome then 0 else if 0 < presentCount xs then 1 else 0)

def streamTicks (m : ℕ) (xs : List (Reply n)) := 2 + loopTicks m none xs

theorem loopTicks_nil (m : ℕ) (a : Reply n) : loopTicks m a [] = 3 := by
  simp [loopTicks, presentCount]

theorem loopTicks_cons (B : Basis m n) (t : Fin m → ℚ) (a c : Reply n) (xs : List (Reply n)) :
    loopTicks m a (c :: xs) = 1 + stepTicks m a c + 2 + loopTicks m (advance B t a c) xs := by
  cases c with
  | none =>
    cases a <;> by_cases pos : 0 < presentCount xs <;>
      simp [loopTicks, presentCount, advance, stepTicks, fetchTicks, updateTicks, pos] <;> omega
  | some y =>
    cases a with
    | none =>
      simp [loopTicks, presentCount, advance, stepTicks, fetchTicks, updateTicks, commitTicks,
        Nat.mul_succ]
      omega
    | some x =>
      rw [advance]
      split <;> simp [loopTicks, presentCount, stepTicks, fetchTicks, updateTicks, commitTicks,
        Nat.mul_succ] <;> omega

def scanLog (p q : ℕ) (B : Basis m n) (t : Fin m → ℚ) (d : ℕ) (a : Reply n) :
    List (Reply n) → Log
  | [] => [none,none,none]
  | c :: xs => [none] ++ (stepLog p q d B t a c ++
      ([none,none] ++ scanLog p q B t (d+2) (advance B t a c) xs))

def streamLog (p q d : ℕ) (B : Basis m n) (t : Fin m → ℚ) (xs : List (Reply n)) : Log :=
  [none,none] ++ scanLog p q B t d none xs

theorem scan_no_stores (p q : ℕ) (B : Basis m n) (t : Fin m → ℚ) (d : ℕ)
    (a : Reply n) (xs : List (Reply n)) : stores (scanLog p q B t d a xs) = [] := by
  induction xs generalizing a d with
  | nil => rfl
  | cons c xs ih =>
    rw [scanLog, stores_append, stores_append, step_no_stores, stores_append, ih]
    rfl

theorem stream_no_stores (p q d : ℕ) (B : Basis m n) (t : Fin m → ℚ) (xs : List (Reply n)) :
    stores (streamLog p q d B t xs) = [] := by
  rw [streamLog, stores_append, scan_no_stores]
  rfl

/-- Induction is over the original list. No step replaces the RAM state
with a mathematical encoding of a new cache. -/
theorem loop_exact (h : Inputs W p q w B t s) (old : Winner W w B t a s)
    (ds : StreamAt W w s d xs) (cur : Cursor d xs.length s)
    (wide : scoreWidth w m n + 1 ≤ (W.env 0).width) :
    ∃ y, Traced W loopText s y (loopTicks m a xs) clientWrites (scanLog p q B t d a xs) ∧
      Winner W w B t (xs.foldl (advance B t) a) y ∧ Cursor (d+2*xs.length) 0 y := by
  induction xs generalizing s a d with
  | nil =>
    have zero : s 221 = 0 := by simpa using cur.count
    rw [loopTicks_nil]
    exact ⟨_, trace_done h.room zero, old.control, by simpa using cur.control⟩
  | cons c xs ih =>
    obtain ⟨u, step, win, next⟩ := step_exact h old ds cur wide
    have fr := step.frame.update (by decide : ctl ∈ clientWrites) 1
    obtain ⟨y, rest, result, last⟩ := ih (h.keep fr) win.control (ds.tail.keep fr) next.control
    have on : 0 < s 221 := by rw [cur.count]; simp
    have bound : bits (s 221) ≤ (W.env 0).width := by
      rw [cur.count]
      apply address_word
      have := ds.finish
      omega
    rw [loopTicks_cons B t]
    refine ⟨y, trace_more h.room on bound step rest, result, ?_⟩
    rw [List.length_cons, show d+2*(xs.length+1) = d+2+2*xs.length by omega]
    exact last

theorem stream_exact (h : Inputs W p q w B t s) (ds : StreamAt W w s d xs)
    (count : s 221 = (xs.length : ℤ)) (addr : s 222 = (d : ℤ))
    (wide : scoreWidth w m n + 1 ≤ (W.env 0).width) :
    ∃ y, Traced W streamText s y (streamTicks m xs) clientWrites (streamLog p q d B t xs) ∧
      Winner W w B t (bestRow B t xs) y ∧ Cursor (d+2*xs.length) 0 y := by
  obtain ⟨u, start, empty, cur⟩ := init_exact h.room count addr
  obtain ⟨y, loop, win, last⟩ := loop_exact (h.keep start.frame) (Winner.empty empty)
    (ds.keep start.frame) cur wide
  exact ⟨y, start.seq loop, win, last⟩

#print axioms trace_done
#print axioms presentCount_eq
#print axioms loopTicks_nil
#print axioms loopTicks_cons
#print axioms scan_no_stores
#print axioms stream_no_stores
#print axioms trace_more
#print axioms loop_exact
#print axioms stream_exact

end CVPRelease.ScoreFold
