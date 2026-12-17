import ExactCVP.ReleaseSpineRAMPlaced

/-! # The last complete iteration and the absence of stale pair accesses -/

namespace CVPRelease.SpineRAM

open LinftySVP.Algorithm (Memory State Program Instr run bits addressBits space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LevelReuse (Cache)
open PickScan (Fraction)
open WindowStep (Input inputBits)
open NextNorm (pack entryBits payloadBits Handoff FrameCall)
open Spine (Frame plan)

variable {n a d b j k l L F : ℕ} {s : ℚ} {p : Fraction} {u v w : Memory}
  {C : Cache n} {W : Window} {sq : Fin n → ℚ} {f g : Frame n} {fs : List (Frame n)}
  {entry z : State} {P : Program}

open LinftySVP.Algorithm (run_add)
open NextNorm (Untouched)

theorem Walk.single (h : Walk W a d sq s C b j p [f] u v) :
    Quiet loop u (loopFuel sq C p [f]) ∧ v 56 = u 56 ∧ v 57 = u 57 := by
  cases h with
  | last one stop =>
    obtain ⟨safe, off, num, den⟩ := one.terminal stop
    rw [loopFuel_single]
    refine ⟨Quiet.last one.start.1.more one.path.steps safe off, ?_⟩
    simp [show ctl = 256 from rfl, Finsupp.update_apply, num, den]

theorem singleton_plan (stop : (Spine.call sq 0 s n).result.variance = none) :
    plan sq s n = [Spine.call sq 0 s n] := by rw [plan, Spine.run, stop]

theorem Placed.single (e : Placed a d sq s C p P entry z L)
    (stop : (Spine.call sq 0 s n).result.variance = none) :
    let k := fuel sq s C p
    Untouched P entry k 56 ∧ Untouched P entry k 57 ∧
    z.mem 56 = entry.mem 56 ∧ z.mem 57 = entry.mem 57 ∧
    z.mem 218 = 1 ∧ z.mem 217 = ((d+6 : ℕ) : ℤ) ∧
    WordsAt z.mem d (record (Spine.call sq 0 s n) p) := by
  intro k
  have eq := singleton_plan stop
  have history := e.proof.walk
  rw [eq] at history
  obtain ⟨safe, num, den⟩ := history.single
  obtain ⟨start, first⟩ := init_trace (room a d n (width C p)) entry.mem
  have no : Quiet text entry.mem k := by
    rw [show k = 2 + loopFuel sq C p (plan sq s n) from rfl, eq]
    exact first.seq start.steps safe
  have path := no P entry rfl e.live e.here
  have out := e.proof.output
  have r := out.rows
  rw [eq] at r
  refine ⟨path 56 (.inl rfl), path 57 (.inr rfl), ?_, ?_, ?_, ?_, r 0 (by simp)⟩
  · simpa [beginMem, Finsupp.update_apply] using num
  · simpa [beginMem, Finsupp.update_apply] using den
  · rw [out.count, eq]; rfl
  · rw [out.cursor, eq]; rfl

/-- The entire terminal interval, from the last positive guard to the
return PC, excludes both old words as sources and as destinations. -/
structure Terminal (a d : ℕ) (sq : Fin n → ℚ) (s : ℚ) (C : Cache n)
    (p : Fraction) (P : Program) (entry z : State) (L : ℕ) : Prop where
  last : let fs := plan sq s n
    let i := fs.length - 1
    let atLast := 2 + spent sq C p (fs.take i)
    ∃ f header back, fs.getLast? = some f ∧ f.finish = n ∧ f.result.variance = none ∧
      run P atLast entry = PMF.pure header ∧ header.pc = entry.pc+2 ∧
      Visit (workspace a d C p) a d i sq s C (seedBits C p) f (actual p i f) P header back L ∧
      atLast + (roundFuel sq C f (actual p i f) + 3) = fuel sq s C p ∧
      run P 3 back = PMF.pure z ∧
      Untouched P header (fuel sq s C p-atLast) 56 ∧
      Untouched P header (fuel sq s C p-atLast) 57 ∧
      z.mem 56 = header.mem 56 ∧ z.mem 57 = header.mem 57

theorem Placed.terminal (e : Placed a d sq s C p P entry z L) :
    Terminal a d sq s C p P entry z L := by
  constructor
  intro fs i atLast
  have len : 0 < fs.length := (Spine.length_plan ..).1
  have hi : i < fs.length := by unfold i; omega
  have last : i+1 = fs.length := by unfold i; omega
  obtain ⟨f, eq, finish, _, stop⟩ := e.proof.chain.terminal
  have name : fs[i] = f := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem hi, ← eq, List.getLast?_eq_getElem?]
  obtain ⟨header, back, reach, pc, visit, endRun, _⟩ := e.timeline.calls i hi
  change Visit _ a d i sq s C _ fs[i] (actual p i fs[i]) P header back L at visit
  rw [name] at visit
  have split := spent_next sq C p fs i hi
  rw [name, last, List.take_length] at split
  have duration : atLast + (roundFuel sq C f (actual p i f)+3) = fuel sq s C p := by
    change 2 + spent sq C p (fs.take i) + _ = 2+(spent sq C p fs+3)
    omega
  have rest : fuel sq s C p-atLast = roundFuel sq C f (actual p i f)+3 := by omega
  have on : run P (2+spent sq C p fs) entry = PMF.pure back := by
    change run P (2+spent sq C p (fs.take (i+1))) entry = _ at endRun
    rwa [last, List.take_length] at endRun
  have done : run P 3 back = PMF.pure z := by
    have path := e.span.run
    change run P (2+(spent sq C p fs+3)) entry = _ at path
    rwa [← Nat.add_assoc, run_add, on, PMF.pure_bind] at path
  obtain ⟨off, num, den, safe⟩ := visit.last stop
  have exit := loop_done (room a d n (width C p)) off (ctrl d 0)
  obtain ⟨endState, mem, _, _, go⟩ := exit.steps back rfl
  have code : At P back.pc (fragment ctl (lowered loop) back.pc) := by
    rw [visit.pc]; exact visit.code
  have same := ExpLoop.same_state (done.symm.trans (go P visit.awake code _ le_rfl).run)
  rw [← same] at mem
  refine ⟨f, header, back, eq, finish, stop, reach, pc, visit, duration, done, ?_⟩
  rw [rest]
  exact ⟨safe.1, safe.2, by simp [mem, show ctl = 256 from rfl, Finsupp.update_apply, num],
    by simp [mem, show ctl = 256 from rfl, Finsupp.update_apply, den]⟩

/-- Strict loss is measured between consecutive outgoing ranks. The
first input rank can coincide with the first outgoing rank. -/
theorem Placed.progress (e : Placed a d sq s C p P entry z L) :
    let fs := readPlan n z.mem
    0 < fs.length ∧ fs.length ≤ n+1 ∧ (fs.map Frame.cut).sum = n ∧
    fs.Pairwise (fun f g => g.remaining < f.remaining) ∧
    (∀ g ∈ fs.tail, 0 < g.cut ∧ g.remaining < g.cols) ∧
    ∃ f, fs.getLast? = some f ∧ f.finish = n ∧ f.remaining = 0 ∧ f.result.variance = none := by
  intro fs
  have tr := e.proof.chain
  have eq : fs = plan sq s n := (e.proof.output.readback tr e.value).1
  rw [eq]
  have cover := tr.covers _ (Spine.head_plan ..)
  exact ⟨(Spine.length_plan ..).1, (Spine.length_plan ..).2,
    by simpa only [Spine.call, Nat.zero_add] using cover, tr.descent, tr.tail_progress, tr.terminal⟩

#print axioms Placed.single
#print axioms Placed.terminal
#print axioms Placed.progress

end CVPRelease.SpineRAM
