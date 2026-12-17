import ExactCVP.ReleaseNextNormUntouched

/-! # Where the host jumps and where it executes the scalar subroutine -/

namespace CVPRelease.NextNorm

open LinftySVP.Algorithm (Memory State Program Instr run bits addressBits space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVPBase (gsLengthSq)
open GramCore (Data Column)
open GramRebase (cache)
open Spec (Basis)
open LevelReuse (Cache)
open PickScan (Fraction pivots)
open WindowStep (cut Input Room window allowance)
open WarmTargets (PairAt)
open ExpLoop (Exact)
open FasterSVP.GDD26.Lib.Binary (gcdIterations gcdIterations_le_size)

variable {m n h a H L : ℕ} {D : ℤ} {X : Data m n} {y : Column m}
  {A : Basis m n} {t : Fin m → ℚ} {s : ℚ} {p : Fraction} {u v : Memory}
  {C : Cache n} {W : Window} {xs : Fin (n-h) → ℚ} {entry z : State} {P : Program}

variable {mid : State} {r k : ℕ}

theorem Untouched.last_jump (pre : Untouched P entry k r)
    (reached : run P k entry = PMF.pure mid)
    (fetch : P[mid.pc]? = some (.jmpPos 55 (mid.pc+37))) (ne : r ≠ 55) :
    Untouched P entry (k+1) r := by
  intro j hj x hx on i hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with before | eq
  · exact pre j before x hx on i hi
  subst j
  rw [reached] at hx
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp hx
  rw [fetch] at hi
  obtain rfl := Option.some.inj hi
  simpa only [memoryAddresses, List.mem_singleton] using ne

theorem guard_fetch (code : At P mid.pc (fragment ctl (lowered guardPair) mid.pc)) :
    P[mid.pc]? = some (.jmpPos 55 (mid.pc+37)) :=
  (Returning.if_parts code).1

/-- The physical invocation of normCore, timed from entry to the appended
guard. The jumps on the two sides of the scalar text are real host jumps. -/
structure Call (W : Window) (P : Program) (mid z : State) (L : ℕ) (q : ℚ)
    (src dst : State) : Prop where
  fall : run P 1 mid = PMF.pure (testState 55 (mid.pc+37) mid)
  next : (testState 55 (mid.pc+37) mid).pc = mid.pc+1
  enter : run P 3 mid = PMF.pure src
  site : src.pc = mid.pc+3
  live : src.halted = false
  num : src.mem 20 = mid.mem 56
  den : src.mem 21 = mid.mem 57
  code : At P src.pc (fragment ctl (lowered Scalar.normCore) src.pc)
  work : PickScan.Execution W Scalar.normCore scratch P src dst
    (coreFuel (mid.mem 56) (mid.mem 57)) (coreFuel (mid.mem 56) (mid.mem 57)) L
  leave : run P (3 + coreFuel (mid.mem 56) (mid.mem 57)) mid = PMF.pure dst
  pair : PairAt dst.mem 20 q
  returnPC : dst.pc = mid.pc+33
  put : At P dst.pc (fragment ctl (lowered (block putOps)) dst.pc)
  edge : At P (mid.pc+35) [.const ctl 1, .jmpPos ctl (mid.pc+37)]
  finish : run P 4 dst = PMF.pure z

theorem proper_call (l : Room W a h C p H)
    (out : WindowStep.Output a h C p xs s u mid.mem)
    (live : mid.halted = false) (code : At P mid.pc (fragment ctl (lowered guardPair) mid.pc))
    (lim : mid.pc+37 ≤ L) (done : run P (tailFuel C h p xs s) mid = PMF.pure z)
    (ht : cut xs s n < n-h) :
    ∃ src dst, Call W P mid z L (nextValue xs s ht) src dst := by
  have on := guard_fetch code
  let b := testState 55 (mid.pc+37) mid
  have start : run P 1 mid = PMF.pure b := LinftySVP.Layered.test_run live on
  obtain ⟨flag, px, pd, wx, wd, val⟩ := raw_ready l out ht
  have pc : b.pc = mid.pc+1 := by
    simp [b, LinftySVP.Algorithm.Structured.testState_pc, flag]
  obtain ⟨_, body, edge, _⟩ := Returning.if_parts code
  have placed : At P b.pc (fragment ctl (lowered reducePair) b.pc) := by
    rw [pc]; exact body
  obtain ⟨v, t, _, take, vn, vd, core, pair, _⟩ := reduce_trace l.layout.room flag px pd
    wx wd (by have := l.word; omega) val
  obtain ⟨src, mem, site, alive, go⟩ := take.steps b rfl
  subst v
  have site' : src.pc = mid.pc+3 := by rw [site, pc]; rfl
  have takeRun : run P 2 b = PMF.pure src :=
    (go P rfl placed.first L (by change b.pc+2 ≤ L; omega)).run
  have atSrc : At P src.pc
      (fragment ctl (.seq (lowered Scalar.normCore) (lowered (block putOps))) src.pc) := by
    rw [site]
    exact placed.second
  have call := atSrc.first
  have enter : run P 3 mid = PMF.pure src := by
    rw [show 3 = 1+2 from rfl, LinftySVP.Algorithm.run_add, start, PMF.pure_bind, takeRun]
  let j := coreFuel (mid.mem 56) (mid.mem 57)
  have work : Runs W Scalar.normCore src.mem j scratch (fun m => m = t) :=
    ⟨t, j, core.steps, le_rfl, rfl, core.frame, core.writes⟩
  have size : (lowered Scalar.normCore).size ≤ W.hi := by
    rw [core_size]; have := l.layout.room; omega
  obtain ⟨dst, _, eq, exec⟩ := PickScan.placed rfl size
    (fun r hr => WindowStep.registers r (scratch_sub hr)) work (alive rfl)
  subst t
  have e := exec P call L (by rw [core_size]; omega)
  rw [Attempt.steps_unique e.path core.steps] at e
  have leave : run P (3+j) mid = PMF.pure dst := by
    rw [LinftySVP.Algorithm.run_add, enter, PMF.pure_bind]
    exact e.span.run
  refine ⟨src, dst, start, pc, enter, site', alive rfl, vn, vd, call, e, leave, pair,
    by rw [e.pc, site', core_size], ?_, edge, ?_⟩
  · rw [e.pc]
    exact atSrc.second
  · have len : tailFuel C h p xs s = 3+j+4 := by
      have rawPair : mid.mem 56 = (raw C h p xs s ht).num ∧
          mid.mem 57 = (raw C h p xs s ht).den := out.pair ht
      rw [tailFuel, dite_eq_left ht]
      unfold j
      rw [rawPair.1, rawPair.2]
      dsimp only [armFuel]
      omega
    rwa [len, LinftySVP.Algorithm.run_add, leave, PMF.pure_bind] at done

/-- The search (including both scans of every candidate), guard fetch,
and the two alternative continuations in the very same host execution. -/
structure Branch (a h : ℕ) (C : Cache n) (p : Fraction) (xs : Fin (n-h) → ℚ) (s : ℚ)
    (P : Program) (entry mid z : State) (L : ℕ) : Prop where
  original : WindowStep.Placed a h C p xs s P entry mid L
  site : mid.pc = entry.pc+154
  here : At P mid.pc (fragment ctl (lowered guardPair) mid.pc)
  fetch : P[mid.pc]? = some (.jmpPos 55 (mid.pc+37))
  finish : run P (tailFuel C h p xs s) mid = PMF.pure z
  prefixIn : PrefixIn guardPair mid.mem (tailFuel C h p xs s) scratch
  reduced : Reduced C h p xs s mid.mem z.mem
  stopped : cut xs s n = n-h →
    mid.mem 55 = 1 ∧ tailFuel C h p xs s = 1 ∧ z = testState 55 (mid.pc+37) mid ∧
      Untouched P entry (fuel C h p xs s) 56 ∧ Untouched P entry (fuel C h p xs s) 57
  taken : ∀ ht : cut xs s n < n-h,
    mid.mem 55 = 0 ∧ ∃ src dst, Call (window a h C p) P mid z L (nextValue xs s ht) src dst

theorem branch (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (hn : 0 < n) (high : 257 ≤ a) (hh : h ≤ n) (hs : 0 < s)
    (val : (p.num : ℚ) / p.den = s) (x : Input a h (cache D X y) p entry.mem)
    (live : entry.halted = false) (code : At P entry.pc (program entry.pc))
    (lim : entry.pc+191 ≤ L)
    (done : run P (fuel (cache D X y) h p (Pick.suffixData (gsLengthSq A) h) s) entry =
      PMF.pure z) :
    ∃ mid, Branch a h (cache D X y) p (Pick.suffixData (gsLengthSq A) h) s P entry mid z L := by
  let l := WindowStep.tight a h (cache D X y) p
  have here : At P entry.pc (fragment ctl (lowered text) entry.pc) := code
  obtain ⟨mid, out, go⟩ := WindowStep.placed rep full hn high hh hs val x live
  have paid := go P here.first L (by omega)
  have site : mid.pc = entry.pc+154 := paid.execution.pc
  have tail : At P mid.pc (fragment ctl (lowered guardPair) mid.pc) := by
    rw [site]; exact here.second
  rw [fuel, paid.continue_run] at done
  obtain ⟨v, steps, answer, _, pre⟩ := guard_exact l out
  obtain ⟨last, mem, _, _, finish⟩ := steps mid rfl
  have eq := ExpLoop.same_state
    (done.symm.trans (finish P paid.execution.live tail L (by rw [guard_size]; omega)).run)
  subst last
  subst v
  have fetch := guard_fetch tail
  refine ⟨mid, paid, site, tail, fetch, done, pre, answer, fun hc => ?_, fun ht =>
    ⟨(raw_ready l out ht).1, proper_call l out paid.execution.live tail (by omega) done ht⟩⟩
  have one : tailFuel (cache D X y) h p (Pick.suffixData (gsLengthSq A) h) s = 1 := by
    rw [tailFuel, dite_eq_right (not_lt.mpr hc.ge)]
  have jump := LinftySVP.Layered.test_run paid.execution.live fetch
  rw [one] at done
  refine ⟨out.words.2.1.mpr hc, one, ExpLoop.same_state (done.symm.trans jump), ?_, ?_⟩
  all_goals
    rw [fuel, one]
    exact (window_untouched rep full hn high hh hs val x live here.first (by omega)
      paid hc (by decide)).last_jump paid.execution.span.run fetch (by decide)

/-- Covers every prefix including the body of Euclid and both return
instructions. In particular the five winning words and the flag survive. -/
theorem Branch.preserved (br : Branch a h C p xs s P entry mid z L)
    (hj : k ≤ tailFuel C h p xs s) {w : State} (hw : w ∈ (run P k mid).support) :
    SameOutside scratch mid.mem w.mem ∧
    (∀ r, 50 ≤ r → r ≤ 55 → w.mem r = mid.mem r) ∧
    (∀ r, 100 ≤ r → r ≠ 256 → w.mem r = mid.mem r) := by
  have keep := (br.prefixIn P mid rfl br.original.execution.live br.here).frame k hj w hw
  refine ⟨keep, fun r lo hi => keep r ?_, fun r lo ne => keep r ?_⟩
  all_goals simp only [scratch, Finset.mem_insert, Finset.mem_singleton]; omega

#print axioms proper_call
#print axioms branch
#print axioms Branch.preserved

end CVPRelease.NextNorm
