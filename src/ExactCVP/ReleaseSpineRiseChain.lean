import ExactCVP.ReleaseSpineRiseVisit

/-! # All visits on one trajectory of a single positioned body -/

namespace CVPRelease.SpineRise

open LinftySVP.Algorithm (Memory State Program Instr run bits addressBits space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RSA.RAM.Lib.Build (Trace)
open PickScan (Fraction power)
open Spine (Frame plan)
open SpineRAM (top record actual Stored)
variable {n b i j d lo hi : ℕ} {u v w : Memory} {p q : Fraction} {W : Window}
  {sq : Fin n → ℚ} {s : ℚ} {f g : Frame n} {fs : List (Frame n)}
variable {k L T : ℕ} {entry z e : State} {P : Program} {x : Text}

open LinftySVP.Algorithm (run_add)
open SpineRAM (join_run)

/-- Index i is chronological. The time at which the header is entered
is the cost of consuming just the rows strictly to its right. -/
def Timeline (d b : ℕ) (p : Fraction) (fs : List (Frame n)) (k : ℕ)
    (P : Program) (entry : State) (L : ℕ) : Prop :=
  ∀ (i : ℕ) (_ : i < k) (hi : i < fs.length), ∃ header start stop back,
    run P (arrival fs k i) entry = PMF.pure header ∧ header.pc = entry.pc ∧
    Round d b p fs i hi P header start stop back L ∧
    run P (arrival fs k i + 1 + ticks fs i) entry = PMF.pure stop ∧
    run P (arrival fs k i + roundTicks fs i) entry = PMF.pure back

theorem Walk.visits (hist : Walk (window d n b) d p fs k u v)
    (h : Schedule sq p fs b) (high : 257 ≤ d) (mem : entry.mem = u) (live : entry.halted = false)
    (site : At P entry.pc (loopProgram entry.pc)) (lim : entry.pc+75 ≤ L) :
    Timeline d b p fs k P entry L := by
  induction hist generalizing entry with
  | done =>
    intro i lt
    exact (Nat.not_lt_zero i lt).elim
  | @pop j hj u w v one _ ih =>
    subst u
    obtain ⟨start, stop, back, eq, round⟩ := one.round h high live site lim
    intro i lt hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with e | less
    · subst i
      rw [arrival_top, Nat.zero_add, Nat.zero_add]
      exact ⟨entry,start,stop,back,rfl,rfl,round,
        join_run round.enter round.visit.placed.exec.span.run,round.span.run⟩
    · have site' : At P back.pc (loopProgram back.pc) := by rw [round.site]; exact site
      obtain ⟨a,c,z,t,reach,pc,visit,returned,finished⟩ := ih eq round.live site'
        (by rw [round.site]; exact lim) i less hi
      rw [Nat.add_assoc] at returned
      simp only [arrival_more fs less, Nat.add_assoc]
      exact ⟨a,c,z,t,join_run round.span.run reach,pc.trans round.site,visit,
        join_run round.span.run returned,join_run round.span.run finished⟩

structure Chain (d b : ℕ) (sq : Fin n → ℚ) (p : Fraction) (fs : List (Frame n))
    (k : ℕ) (P : Program) (entry z : State) (L : ℕ) : Prop where
  high : 257 ≤ d
  schedule : Schedule sq p fs b
  cap : k ≤ fs.length
  history : Walk (window d n b) d p fs k entry.mem z.mem
  placed : Placed d n b d (top d k) loop P entry z (fuel fs k) (loopBound n) L
  timeline : Timeline d b p fs k P entry L

/-- Consume an arbitrary still-live prefix. The case k = 0 executes just
the failed guard and exit transfer, without loading a word. -/
theorem consume (h : Schedule sq p fs b) (high : 257 ≤ d) (hk : k ≤ fs.length)
    (rd : Ready d p fs k entry.mem) (live : entry.halted = false) :
    ∃ z, Ready d p fs 0 z.mem ∧ ∀ P, At P entry.pc (loopProgram entry.pc) →
      ∀ L, entry.pc+75 ≤ L → Chain d b sq p fs k P entry z L := by
  obtain ⟨v,hist⟩ := walk h high hk rd
  have path := hist.path h (room ..)
  obtain ⟨z,mem,go⟩ := path.place loop_checked (by rw [loop_size]; decide) (loop_le h hk) live
  subst v
  exact ⟨z,(hist.finish high).1,fun P site L lim =>
    ⟨high,h,hk,hist,go P site L lim,hist.visits h high rfl live site lim⟩⟩

variable {a c y t : State}

theorem Chain.runs (h : Chain d b sq p fs k P entry z L) :
    Runs (window d n b) loop entry.mem (loopBound n) writes
      (fun m => Walk (window d n b) d p fs k entry.mem m ∧ Ready d p fs 0 m) :=
  h.history.runs h.schedule (room ..) h.high h.cap

theorem Chain.finish (h : Chain d b sq p fs k P entry z L) (pos : 0 < k) :
    Result d p fs 0 (pos.trans_le h.cap) z.mem :=
  (h.history.finish h.high).2 pos _

theorem Chain.visit (h : Chain d b sq p fs k P entry z L) (hi : i < k) :
    ∃ header start stop back,
      run P (arrival fs k i) entry = PMF.pure header ∧ header.pc = entry.pc ∧
      Round d b p fs i (hi.trans_le h.cap) P header start stop back L ∧
      run P (arrival fs k i+1+ticks fs i) entry = PMF.pure stop ∧
      run P (arrival fs k i+roundTicks fs i) entry = PMF.pure back :=
  h.timeline i hi _

/-- The return from the later chronological row and the entry for the
earlier one are separated by exactly the two transfer instructions and
one true loop test. No reinitialization or change of host is involved. -/
theorem Chain.adjacent (h : Chain d b sq p fs k P entry z L) (hi : i+1 < k) :
    ∃ laterHead laterSrc laterRet common earlierSrc earlierRet earlierBack,
      run P (arrival fs k (i+1)) entry = PMF.pure laterHead ∧
      Round d b p fs (i+1) (hi.trans_le h.cap) P laterHead laterSrc laterRet common L ∧
      run P (arrival fs k i) entry = PMF.pure common ∧
      Round d b p fs i (by have := h.cap; omega) P common earlierSrc earlierRet earlierBack L ∧
      run P 3 laterRet = PMF.pure earlierSrc ∧ earlierSrc.pc = laterSrc.pc ∧
      earlierSrc.mem = laterRet.mem.update ctl 1 := by
  obtain ⟨a,c,y,t,reach,_,late,_,endLate⟩ := h.visit hi
  obtain ⟨a',c',y',t',reach',_,early,_⟩ := h.visit (show i < k by omega)
  rw [arrival_next fs hi] at endLate
  obtain rfl : t = a' := ExpLoop.same_state (endLate.symm.trans reach')
  exact ⟨a,c,y,t,c',y',t',reach,late,reach',early,join_run late.leave early.enter,
    by rw [early.pc,late.site,late.pc],early.mem.trans late.control⟩

theorem Chain.resume (h : Chain d b sq p fs k P entry z L) (r : ℕ) :
    run P (fuel fs k+r) entry = run P r z := h.placed.exec.continue_run _

theorem Chain.exit (h : Chain d b sq p fs k P entry z L) (pos : 0 < k) :
    ∃ back, run P (fuel fs k-3) entry = PMF.pure back ∧ back.pc = entry.pc ∧
      Result d p fs 0 (pos.trans_le h.cap) back.mem ∧ run P 3 back = PMF.pure z := by
  obtain ⟨head,start,stop,back,_,pc,r,_,endAt⟩ := h.visit pos
  have len := arrival_end fs pos
  refine ⟨back,by rw [← len,Nat.add_sub_cancel]; exact endAt,r.site.trans pc,r.result,?_⟩
  have ret := h.placed.exec.span.run
  rwa [← len,run_add,endAt,PMF.pure_bind] at ret

#print axioms Walk.visits
#print axioms consume
#print axioms Chain.adjacent
#print axioms Chain.exit

end CVPRelease.SpineRise
