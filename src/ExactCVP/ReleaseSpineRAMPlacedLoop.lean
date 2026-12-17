import ExactCVP.ReleaseSpineRAMVisit

/-! # All visits are prefixes of the very same host execution -/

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
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix writeTarget)
open NextNorm (Untouched)

variable {header back : State}

/-- One paid interval from the loop header to the next visit to that PC.
For a stop, safety extends through the final exit transfer as well. -/
structure Visit (W : Window) (a d j : ℕ) (sq : Fin n → ℚ) (s : ℚ) (C : Cache n)
    (b : ℕ) (f : Frame n) (p : Fraction) (P : Program) (header back : State) (L : ℕ) : Prop where
  ready : Ready a d j C f p header.mem
  legal : Admissible sq s C b f p
  live : header.halted = false
  code : At P header.pc (fragment ctl (lowered loop) header.pc)
  span : Span W L P header back (roundFuel sq C f p)
  stores : WritePrefix P header (roundFuel sq C f p) (writes (top d j) 1)
  frame : SameOutside (writes (top d j) 1) header.mem back.mem
  pc : back.pc = header.pc
  awake : back.halted = false
  cursor : back.mem 217 = (top d (j+1) : ℤ)
  count : back.mem 218 = ((j+1 : ℕ) : ℤ)
  row : WordsAt back.mem (top d j) (record f p)
  call : 0 < n → ∃ src ret, Invocation a sq s C b f p P header src ret L
  next : ∀ g, Spine.Follows f g →
    Ready a d (j+1) C g (pack g.variance) back.mem ∧
      ∃ src ret, Update W a d j sq C f g p P header src ret back L
  last : f.result.variance = none →
    back.mem 219 = 0 ∧ back.mem 56 = header.mem 56 ∧ back.mem 57 = header.mem 57 ∧
    Untouched P header (roundFuel sq C f p + 3) 56 ∧
    Untouched P header (roundFuel sq C f p + 3) 57

theorem Round.place (leg : Round W a d j sq s C b f p u v)
    (lay : Layout a d n) (hj : j ≤ n) (reg : 256 < W.hi)
    (he : header.mem = u) (live : header.halted = false)
    (code : At P header.pc (fragment ctl (lowered loop) header.pc))
    (lim : header.pc+228 ≤ L) :
    ∃ back, back.mem = v.update ctl 1 ∧ Visit W a d j sq s C b f p P header back L := by
  subst u
  have here : At P header.pc (fragment ctl (.whilePos 219 (lowered body)) header.pc) := code
  obtain ⟨head, _, inside, edge⟩ := here.whileParts
  let start := testState 219 (header.pc+3) header
  have pos : 0 < header.mem 219 := by rw [leg.start.1.more]; decide
  have pc : start.pc = header.pc+3 := by
    simp [start, LinftySVP.Algorithm.Structured.testState_pc, pos]
  have atBody : At P start.pc (fragment ctl (lowered body) start.pc) := pc ▸ inside
  have guard : Span W L P header start 1 := Steps.testSpan live head (by omega)
    (by omega) (by rw [leg.start.1.more]; exact WarmTargets.one_width W)
  obtain ⟨z, mem, loc, on, go⟩ := leg.path.steps start rfl
  have work := go P rfl atBody L (by rw [body_size]; omega)
  have tail : At P z.pc [.const ctl 1, .jmpPos ctl header.pc] := by rw [loc, pc]; exact edge
  let back := transfer ctl header.pc z
  have backMem : back.mem = v.update ctl 1 := by
    rw [show back = transfer ctl header.pc z from rfl,
      LinftySVP.Algorithm.Structured.transfer_mem, mem]
  have ret : Span W L P z back 2 := Steps.transferSpan (on rfl) tail (by omega) reg
  have path := (guard.join work).join ret
  have keep (r : ℕ) (hr : r ≠ 256) : back.mem r = v r := by
    simp [backMem, Finsupp.update_apply, show ctl = 256 from rfl, hr]
  have prefixWrites : WritePrefix P header (roundFuel sq C f p) (writes (top d j) 1) :=
    Build.Trace.append (guard.join work).run
      (Build.Trace.append guard.run (Build.Trace.first head (by simp [writeTarget]))
        (leg.path.writes P start rfl rfl atBody))
      (Build.Trace.edge (on rfl) tail (ctrl _ _))
  refine ⟨back, backMem, leg.start.1, leg.start.2, live, code, path, prefixWrites,
    ?_, transfer_pc .., rfl, (keep _ (by decide)).trans leg.cursor,
    (keep _ (by decide)).trans leg.count, ?_, fun hn => ?_, fun g link => ?_, fun stop => ?_⟩
  · rw [backMem]; exact leg.path.frame.update (ctrl _ _) 1
  · intro i
    have := lay.cursor j
    exact (keep _ (by omega)).trans (leg.row i)
  · exact invocation lay.high hn leg guard.run rfl pc rfl atBody lim
  · exact ⟨backMem.symm ▸ leg.next g link,
      update lay hj leg link guard.run rfl pc rfl atBody lim path.run⟩
  · obtain ⟨safe, off, num, den⟩ := leg.terminal stop
    have quiet := Quiet.last leg.start.1.more leg.path.steps safe off P header rfl live code
    exact ⟨(keep _ (by decide)).trans off, (keep _ (by decide)).trans num,
      (keep _ (by decide)).trans den, quiet 56 (.inl rfl), quiet 57 (.inr rfl)⟩

theorem spent_more (sq : Fin n → ℚ) (C : Cache n) (p : Fraction)
    (f g : Frame n) (fs : List (Frame n)) (i : ℕ) :
    spent sq C p ((f::g::fs).take (i+1)) =
      roundFuel sq C f p + spent sq C (pack g.variance) ((g::fs).take i) := by
  cases i <;> simp [spent, total_eq]

theorem spent_next (sq : Fin n → ℚ) (C : Cache n) (p : Fraction)
    (fs : List (Frame n)) (i : ℕ) (hi : i < fs.length) :
    spent sq C p (fs.take (i+1)) = spent sq C p (fs.take i) +
      roundFuel sq C fs[i] (actual p i fs[i]) := by
  rw [List.take_succ_eq_append_getElem hi]
  unfold actual
  cases i with
  | zero => simp [spent, total_eq]
  | succ i =>
    cases fs with
    | nil => simp at hi
    | cons f fs =>
      rw [List.take_succ_cons, List.cons_append, spent, spent, total_eq, total_eq, List.map_append,
        List.sum_append, Nat.add_assoc]
      simp

theorem spent_le (sq : Fin n → ℚ) (C : Cache n) (p : Fraction)
    (fs : List (Frame n)) (i : ℕ) : spent sq C p (fs.take i) ≤ spent sq C p fs := by
  cases i with
  | zero => exact Nat.zero_le _
  | succ i =>
    cases fs with
    | nil => exact le_rfl
    | cons f fs =>
      rw [List.take_succ_cons, spent, spent, total_eq, total_eq]
      apply Nat.add_le_add_left
      conv => rhs; rw [← List.take_append_drop i fs, List.map_append, List.sum_append]
      exact Nat.le_add_right ..

/-- Each index has a real entry time from the preceding records, including
the unreduced initial invocation. -/
theorem Walk.visit (h : Walk W a d sq s C b j p fs u v)
    (lay : Layout a d n) (cap : j+fs.length ≤ n+1) (reg : 256 < W.hi)
    (he : entry.mem = u) (live : entry.halted = false)
    (code : At P entry.pc (fragment ctl (lowered loop) entry.pc))
    (lim : entry.pc+228 ≤ L) :
    ∀ i (hi : i < fs.length), ∃ header back,
      run P (spent sq C p (fs.take i)) entry = PMF.pure header ∧ header.pc = entry.pc ∧
      Visit W a d (j+i) sq s C b fs[i] (actual p i fs[i]) P header back L := by
  induction h generalizing entry with
  | @last j p f u z one stop =>
    intro i hi
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    have hj : j ≤ n := Nat.le_of_succ_le_succ cap
    obtain ⟨back, _, go⟩ := one.place lay hj reg he live code lim
    exact ⟨entry, back, rfl, rfl, go⟩
  | @more j p f g fs u z v one edge rest ih =>
    rw [List.length_cons] at cap
    obtain ⟨back, mem, go⟩ := one.place lay (by omega) reg he live code lim
    intro i hi
    cases i with
    | zero => exact ⟨entry, back, rfl, rfl, go⟩
    | succ i =>
      have atBack : At P back.pc (fragment ctl (lowered loop) back.pc) := by rw [go.pc]; exact code
      obtain ⟨e, ret, arrive, pc, visit⟩ := ih (by omega) mem go.awake atBack
        (by rw [go.pc]; exact lim) i (Nat.lt_of_succ_lt_succ hi)
      rw [spent_more, List.getElem_cons_succ, show j+i.succ = j+1+i by omega]
      refine ⟨e, ret, join_run go.span.run arrive, pc.trans go.pc, ?_⟩
      cases i <;> exact visit

/-- This combines consecutive header arrival times with the exact
subroutine placements. The caller need not supply any of these times. -/
structure Timeline (a d : ℕ) (sq : Fin n → ℚ) (s : ℚ) (C : Cache n)
    (p : Fraction) (P : Program) (entry : State) (L : ℕ) : Prop where
  calls : ∀ i (hi : i < (plan sq s n).length),
    let fs := plan sq s n
    let start := 2 + spent sq C p (fs.take i)
    let finish := 2 + spent sq C p (fs.take (i+1))
    ∃ header back, run P start entry = PMF.pure header ∧ header.pc = entry.pc+2 ∧
      Visit (workspace a d C p) a d i sq s C (seedBits C p)
        fs[i] (actual p i fs[i]) P header back L ∧
      run P finish entry = PMF.pure back ∧ finish + 3 ≤ fuel sq s C p

theorem Complete.timeline (h : Complete a d sq s C p entry.mem v)
    (lay : Layout a d n) (live : entry.halted = false)
    (code : At P entry.pc (program entry.pc)) (lim : entry.pc+230 ≤ L) :
    Timeline a d sq s C p P entry L := by
  let W := workspace a d C p
  have reg : 256 < W.hi := room ..
  have place : At P entry.pc (fragment ctl (lowered text) entry.pc) := code
  obtain ⟨start, mem, pc, on, go⟩ := (init_trace reg entry.mem).1.steps entry rfl
  have head : start.pc = entry.pc+2 := pc
  have begin := (go P live place.first L (by change entry.pc+2 ≤ L; omega)).run
  have inside : At P start.pc (fragment ctl (lowered loop) start.pc) := by
    rw [pc]; exact place.second
  have all := h.walk.visit (L := L) lay (by rw [Nat.zero_add]; exact (Spine.length_plan ..).2)
    reg mem (on live) inside (by omega)
  constructor
  intro i hi fs st en
  obtain ⟨header, back, reach, site, visit⟩ := all i hi
  rw [Nat.zero_add] at visit
  have arrive := join_run begin reach
  refine ⟨header, back, arrive, site.trans head, visit, ?_, ?_⟩
  · unfold en
    rw [spent_next sq C p fs i hi, ← Nat.add_assoc]
    exact join_run arrive visit.span.run
  · have le := spent_le sq C p fs (i+1)
    change 2 + spent sq C p (fs.take (i+1)) + 3 ≤ 2 + (spent sq C p fs + 3)
    omega

#print axioms Round.place
#print axioms Walk.visit
#print axioms Complete.timeline

end CVPRelease.SpineRAM
