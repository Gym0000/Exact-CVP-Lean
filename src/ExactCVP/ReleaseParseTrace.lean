import ExactCVP.ReleaseParseExit

/-!
# The write prefix of the stream reader

A path with a single upper bound on writes would also allow writes in
the gap before the array. Split every iteration at the actual store,
using the small-register path for the reader and the two-cell structured
certificate for the writer. Keep the position of each store in the trace.
-/

namespace CVPRelease.Parse

open LinftySVP.Algorithm (Program State Memory run)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib.Compose (writePrefix_mono writePrefix_append)
open CVPBase CVPBase.Encoding
open CVPBase.IntegerStream (Stable Slice Placed)
open Pilot.Relay (lower)

variable {P : Program} {s t u : State} {e a stop w d N F L j k : ℕ}
  {fs : List Signed} {xs tail : List Bool} {f : Signed}

/-- An actual deterministic live segment with a write restriction at every step. -/
structure Segment (P : Program) (s t : State) (j N : ℕ) : Prop where
  law : run P j s = PMF.pure t
  live : t.halted = false
  pre : WritePrefix P s j (writes N)

theorem Segment.join (p : Segment P s t j N) (q : Segment P t u k N) :
    Segment P s u (j + k) N :=
  ⟨(Input.continue_run p.law k).trans q.law, q.live, writePrefix_append p.law p.pre q.pre⟩

theorem Segment.frame (p : Segment P s t j N) : SameOutside (writes N) s.mem t.mem :=
  p.pre.frame j le_rfl t (by rw [p.law]; simp)

theorem slice_frame {m r : Memory} (h : Slice m a xs) (gap : 30 + N ≤ a)
    (fr : SameOutside (writes N) m r) : Slice r a xs :=
  fun i hi => (fr (a + i) (by rw [mem_writes]; omega)).trans (h i hi)

private theorem low_path {b c cost : ℕ} {m : Memory}
    (path : RAM.Path (lower P) 12 cost b s.mem c m k)
    (pc : s.pc = b) (live : s.halted = false) (N : ℕ) :
    ∃ t, Segment P s t k N ∧ t.pc = c ∧ t.mem = m := by
  obtain ⟨t, law, pos, data, halt, _⟩ := Input.path_run_old path pc rfl live
  exact ⟨t, ⟨law, halt, writePrefix_mono (Input.path_writes path pc rfl live)
    Finset.subset_union_left⟩, pos, data⟩

/-- The accumulator, next source position and actual indirect store pointer
immediately before the commit text. -/
structure Ready (e a d : ℕ) (f : Signed) (s : State) : Prop where
  pc : s.pc = e + 38
  live : s.halted = false
  ptr : s.mem 1 = ↑(a + f.wire.length)
  value : s.mem 0 = f.integer
  dst : s.mem 7 = ↑d
  one : s.mem 8 = 1

/-- Instructions up to the store in one complete iteration. -/
def scanSteps (f : Signed) : ℕ := 2 + (19 * f.digits.length + 21)

/-- Two instructions for the commit, one for the back edge. -/
def roundSteps (f : Signed) : ℕ := scanSteps f + 2 + 1

/-- Offset from the loop head to the store of the field following pre. -/
def offset (pre : List Signed) (f : Signed) : ℕ :=
  (pre.map roundSteps).sum + scanSteps f

/-- From the loop head to the first instruction of the final count. -/
def loopSteps (fs : List Signed) (tail : List Bool) : ℕ :=
  (fs.map roundSteps).sum + exitSteps tail

/-- Exact duration, including all three startup and two count instructions. -/
def ticks (fs : List Signed) (tail : List Bool) : ℕ := 3 + loopSteps fs tail + 2

/-- Position of the count block within the same run, with its input cursor. -/
structure CountPoint (P : Program) (s : State) (e dst k j : ℕ) : Prop where
  duration : j = k + 2
  reach : ∃ u, run P k s = PMF.pure u ∧ u.pc = e + 44 ∧ u.halted = false ∧ u.mem 7 = ↑dst

theorem CountPoint.prepend {i : ℕ} (point : CountPoint P t e d k j)
    (law : run P i s = PMF.pure t) : CountPoint P s e d (i + k) (i + j) := by
  obtain ⟨u, found, rest⟩ := point.reach
  exact ⟨by rw [point.duration, Nat.add_assoc], u, (Input.continue_run law k).trans found, rest⟩

/-- Locations of every store, indexed by occurrence, with exact fuel.
The initial delay is three for the whole image and zero at the loop head. -/
def Calls (P : Program) (s : State) (e a d delay : ℕ) (fs : List Signed) (j : ℕ) : Prop :=
  ∀ (pre : List Signed) (f : Signed) (rest : List Signed), fs = pre ++ f :: rest →
    delay + offset pre f + 2 ≤ j ∧ ∃ u,
      run P (delay + offset pre f) s = PMF.pure u ∧
      Ready e (a + (pack pre).length) (d + pre.length) f u

/-- One field reaches a genuine structured store, then jumps back to the test. -/
private theorem round_run (place : At P e (code e))
    (h : Placed (lower P) e stop w) (pc : s.pc = e + 3) (live : s.halted = false)
    (st : Stable stop d s.mem) (ptr : s.mem 1 = ↑a) (lo : 30 ≤ d) (hi : d < 30 + N)
    (gap : 30 + N ≤ a) (room : a + f.wire.length ≤ stop) (cap : stop ≤ F)
    (fit : f.digits.length ≤ L) (wide : L ≤ w) (raw : Slice s.mem a (f.wire ++ xs)) :
    ∃ t, Segment P s t (roundSteps f) N ∧ t.pc = e + 3 ∧ Stable stop (d+1) t.mem ∧
      t.mem 1 = ↑(a + f.wire.length) ∧
      ∃ u, run P (scanSteps f) s = PMF.pure u ∧ Ready e a d f u := by
  have pos : a < stop := by have := f.wire_length; omega
  obtain ⟨r, test, stable, cur⟩ := IntegerStream.test h st ptr pos.le
  rw [ite_eq_left pos] at test
  obtain ⟨v, field, here, val, next⟩ :=
    IntegerStream.field h stable cur (by omega) room (fit.trans wide)
      (raw.keep test (by omega))
  obtain ⟨u, read, upc, um⟩ := low_path (test.seq field) pc live N
  rw [← um] at here val next
  have writer := commit_block here.out here.one val lo (by omega : d < F)
    ((IntegerStream.integer_width f).trans fit)
  obtain ⟨y, hit⟩ := writer.visit (P := P) read.live (by rw [upc]; exact commit_at place)
  have paid : Segment P u y 2 N := by
    refine ⟨hit.span.run, hit.live, writePrefix_mono hit.writes ?_⟩
    intro i hi'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi'
    rw [mem_writes]
    omega
  have one : y.mem 8 = 1 := (hit.frame _ (by simp; omega)).trans here.one
  have state : Stable stop (d+1) y.mem := by
    refine ⟨(hit.frame _ (by simp; omega)).trans here.last, ?_, one⟩
    rw [hit.mem]
    exact (commit_values here.out here.one val lo).2
  have ypc : y.pc = e + 40 := by
    have : y.pc = u.pc + 2 := hit.pc
    omega
  obtain ⟨t, back, atHead, tm⟩ := low_path (h.jump 40 3 rfl (by decide) one) ypc hit.live N
  refine ⟨t, (read.join paid).join back, atHead, tm.symm ▸ state, ?_,
    u, read.law, upc, read.live, next, val, here.out, here.one⟩
  rw [tm]
  exact (hit.frame _ (by simp; omega)).trans next

/-- The last iteration, including a partial unary scan, has no store.
Every preceding complete iteration adds one store at a distinct address. -/
private theorem loop_run (place : At P e (code e)) (h : Placed (lower P) e stop w)
    (pc : s.pc = e + 3) (live : s.halted = false) (st : Stable stop d s.mem)
    (ptr : s.mem 1 = ↑a) (lo : 30 ≤ d) (hi : d + fs.length ≤ 30 + N)
    (gap : 30 + N ≤ a) (endPos : a + (pack fs ++ tail).length = stop) (cap : stop ≤ F)
    (small : ∀ f ∈ fs, f.digits.length ≤ L) (wide : L ≤ w)
    (raw : Slice s.mem a (pack fs ++ tail)) (ending : tail = [] ∨ Truncated tail) :
    ∃ j t, Segment P s t j N ∧ t.pc = e + 46 ∧
      CountPoint P s e (d + fs.length) (loopSteps fs tail) j ∧ Calls P s e a d 0 fs j := by
  induction fs generalizing s a d with
  | nil =>
    obtain ⟨m, path, out⟩ := to_count (tail := tail) h st (by omega) ptr endPos raw ending
    obtain ⟨u, before, upc, um⟩ := low_path path pc live N
    rw [← um] at out
    obtain ⟨t, hit⟩ := (count_block out lo).visit (P := P) before.live
      (by rw [upc]; exact count_at place)
    have last : Segment P u t 2 N := by
      refine ⟨hit.span.run, hit.live, writePrefix_mono hit.writes ?_⟩
      intro i hi'
      simp only [Input.countWrites, Finset.mem_Ico] at hi'
      rw [mem_writes]
      omega
    have pos : t.pc = u.pc + 2 := hit.pc
    refine ⟨_, t, before.join last, by omega, ?_, by intro pre f rest eq; simp at eq⟩
    simp only [loopSteps, List.map_nil, List.sum_nil, Nat.zero_add, List.length_nil, Nat.add_zero]
    exact ⟨rfl, u, before.law, upc, before.live, out⟩
  | cons f fs ih =>
    rw [pack_cons, List.append_assoc] at raw endPos
    rw [List.length_append] at endPos
    rw [List.length_cons] at hi
    obtain ⟨fit, more⟩ := List.forall_mem_cons.mp small
    obtain ⟨v, first, pos, state, cur, u, law, ready⟩ := round_run place h pc live st ptr
      lo (by omega : d < 30 + N) gap (by omega) cap fit wide raw
    have rest := (slice_frame raw gap first.frame).drop
    obtain ⟨k, t, last, out, point, calls⟩ := ih pos first.live state cur (by omega) (by omega)
      (by omega) (by omega) more rest
    refine ⟨_, t, first.join last, out, ?_, ?_⟩
    · rw [List.length_cons, show d + (fs.length + 1) = d + 1 + fs.length by omega,
        show loopSteps (f :: fs) tail = roundSteps f + loopSteps fs tail by
          simp [loopSteps, Nat.add_assoc]]
      exact point.prepend first.law
    intro pre b bs eq
    cases pre with
    | nil =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      simp only [offset, List.map_nil, List.sum_nil, Nat.zero_add, pack_nil, List.length_nil,
        Nat.add_zero]
      exact ⟨by unfold roundSteps; omega, u, law, ready⟩
    | cons c pre =>
      obtain ⟨rfl, eq'⟩ := List.cons.inj eq
      obtain ⟨bound, x, hx, rx⟩ := calls pre b bs eq'
      rw [Nat.zero_add] at bound hx
      have shift : 0 + offset (f :: pre) b = roundSteps f + offset pre b := by
        simp [offset, Nat.add_assoc]
      rw [shift]
      refine ⟨by omega, x, (Input.continue_run first.law _).trans hx, ?_⟩
      rw [pack_cons, List.length_append, List.length_cons, ← Nat.add_assoc,
        show d + (pre.length + 1) = d + 1 + pre.length by omega]
      exact rx

/-- A second traversal of the proof of execution, this time keeping the
noncontiguous footprint and each commit position. No second run is appended. -/
theorem trace_run (place : At P s.pc (code s.pc)) (live : s.halted = false)
    (ptr : s.mem 1 = ↑a) (len : s.mem 0 = ↑xs.length) (raw : Slice s.mem a xs)
    (gap : 30 + fs.length ≤ a) (cap : a + xs.length ≤ F) (fr : Framing xs fs tail) :
    ∃ j t, Segment P s t j fs.length ∧ t.pc = s.pc + 46 ∧
      CountPoint P s s.pc (30 + fs.length) (3 + loopSteps fs tail) j ∧
      Calls P s s.pc a 30 3 fs j := by
  let w := IntegerStream.width s.pc (a + xs.length) xs.length
  have h : Placed (lower P) s.pc (a + xs.length) w :=
    ⟨placed place, by unfold w IntegerStream.width; omega, by unfold w IntegerStream.width; omega⟩
  obtain ⟨v, enter⟩ := (init_block ptr len (by omega) cap).visit live (init_at place)
  have first : Segment P s v 3 fs.length := by
    refine ⟨enter.span.run, enter.live, writePrefix_mono enter.writes ?_⟩
    intro i hi
    rw [Finset.mem_Ico] at hi
    rw [mem_writes]
    omega
  have pos : v.pc = s.pc + 3 := enter.pc
  have data := init_values ptr len
  rw [← enter.mem] at data
  have slice := slice_frame raw gap first.frame
  rw [fr.wire] at slice
  obtain ⟨j, t, last, pc, point, seen⟩ := loop_run place h pos enter.live data.1 data.2
    le_rfl le_rfl gap (by rw [← fr.wire]) cap (fun _ hf => fr.width hf)
    (Nat.le_add_left ..) slice fr.ending
  refine ⟨_, t, first.join last, pc, point.prepend first.law, ?_⟩
  intro pre f rest eq
  obtain ⟨bound, u, law, ready⟩ := seen pre f rest eq
  rw [Nat.zero_add] at bound law
  exact ⟨by omega, u, (Input.continue_run first.law _).trans law, ready⟩

end CVPRelease.Parse

#print axioms CVPRelease.Parse.trace_run
