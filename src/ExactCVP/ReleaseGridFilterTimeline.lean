import ExactCVP.ReleaseGridFilterAccess

/-! # Paid visits at the single embedded WindowStep search site -/

namespace CVPRelease.GridFilter

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run run_add instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open GramCore (Data Column)
open GramRebase (cache)
open CacheRAM (Materialized)
open Spec (Basis)
open LevelReuse (Cache)
open Grid (Width)
open GridRAM (pack PairAt pairValue)
open ExpLoop (Exact)
open CVPBase (gsLengthSq)

variable {m n a p b d k j r : ℕ} {D : ℤ} {X : Data m n} {y : Column m}
  {A : Basis m n} {t : Fin m → ℚ} {q : Width} {qs : List Width} {u v : Memory}
  {C : Cache n} {W : Window} {s z : State} {P : Program}

variable {xs ys : List Width} {g : State}

/-- Each occurrence has its own visit, specified by the prefix before it.
All clocks count from the original caller, including earlier back edges. -/
structure VisitAt (a : ℕ) (C : Cache n) (A : Basis m n) (p b d : ℕ)
    (xs : List Width) (q : Width) (ys : List Width) (P : Program)
    (s g x start last : State) : Prop where
  head : Head (window a b d C (xs ++ q :: ys)) a C A p b d xs (q :: ys) P s g
  loadRun : run P (guardClock A d xs + 1) s = PMF.pure x
  loadPC : x.pc = s.pc+12
  loads : Chunks.Follows P x (reads (p+2*xs.length) q)
  reached : run P (callClock A d xs) s = PMF.pure start
  site : start.pc = s.pc+19
  code : At P start.pc (WindowStep.searchProgram start.pc)
  live : start.halted = false
  input : WindowStep.Input a 0 C (fraction q) start.mem
  paid : PickScan.Execution (WindowStep.window a 0 C (fraction q)) WindowStep.search
    WindowStep.searchWrites P start last (searchSteps A q) (15+PickLoop.ticks n n) (s.pc+158)
  returned : run P (returnClock A d xs q) s = PMF.pure last
  pc : last.pc = s.pc+144
  chosen : WindowStep.Chosen a 0 C (fraction q) (Pick.suffixData (gsLengthSq A) 0)
    (GridSolve.decode q) last.mem
  cut : last.mem 51 = (lower A q : ℤ)
  original : last.mem 212 = (q.1 : ℤ) ∧ last.mem 213 = (q.2 : ℤ)
  compare : ∃ test arm, Decision P s (returnClock A d xs q) s.pc d (dest A b d xs) q
    (lower A q) test arm

theorem visit_at (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (hn : 0 < n) (l : Layout a p b n (xs ++ q :: ys).length) (pos : Positive (xs ++ q :: ys))
    (input : Input a (cache D X y) p b d (xs ++ q :: ys) s.mem)
    (live : s.halted = false) (code : At P s.pc (program s.pc)) :
    ∃ g x start last, VisitAt a (cache D X y) A p b d xs q ys P s g x start last := by
  obtain ⟨g, h⟩ := head_at rep full hn (tight l _ _) pos input live code
  let x := testState 113 (g.pc+3) g
  obtain ⟨test, position, atX, _⟩ := h.body code
  have arrive : run P (guardClock A d xs + 1) s = PMF.pure x := by
    rw [run_add, h.reached, PMF.pure_bind, test]
  have read := fetch_log h.room.lay.gridHigh h.source.split.1 h.cursor P x rfl rfl atX.first
  obtain ⟨u, path, ⟨cur, args⟩, _, _⟩ := fetch_exact h.room h.source h.cursor
  obtain ⟨start, mem, pc, alive, go⟩ := path x rfl
  subst u
  have call : run P (callClock A d xs) s = PMF.pure start := by
    rw [callClock, ← Nat.add_assoc, run_add, arrive, PMF.pure_bind]
    exact (go P rfl atX.first _ le_rfl).run
  have bodyPC : x.pc = s.pc+12 := by rw [position, h.pc]
  have startPC : start.pc = s.pc+19 := by rw [pc, bodyPC]; rfl
  have loc : At P start.pc (WindowStep.searchProgram start.pc) := by
    rw [pc]
    exact atX.second.first
  obtain ⟨last, chosen, exec⟩ := WindowStep.search_placed rep full hn l.cacheHigh (Nat.zero_le _)
    (positive_decode (pos q (by simp))) (fraction_val q) args (alive rfl)
  have paid := exec P loc (s.pc+158) (by omega)
  have ret : run P (returnClock A d xs q) s = PMF.pure last := by
    rw [returnClock, run_add, call, PMF.pure_bind]
    exact paid.span.run
  have finish : last.pc = s.pc+144 := by rw [paid.pc, WindowStep.search_size, startPC]
  have tail : At P last.pc (fragment ctl (lowered select) last.pc) := by
    rw [paid.pc, pc]
    exact atX.second.second
  exact ⟨g, x, start, last, h, arrive, bodyPC, read, call, startPC, loc, alive rfl,
    args, paid, ret, finish, chosen, measured chosen, ⟨chosen.input.num, chosen.input.den⟩,
    decision_at ret finish paid.live (cur.after_search paid.frame) h.room.lay.high
      chosen.input.num chosen.input.den (measured chosen) tail⟩

def Timeline (a : ℕ) (C : Cache n) (A : Basis m n) (p b d : ℕ) (qs : List Width)
    (P : Program) (s : State) : Prop :=
  ∀ xs q ys, qs = xs ++ q :: ys → ∃ g x start last,
    VisitAt a C A p b d xs q ys P s g x start last

theorem Timeline.index (h : Timeline a C A p b d qs P s) (hj : j < qs.length) :
    ∃ g x start last, VisitAt a C A p b d (qs.take j) qs[j] (qs.drop (j+1))
      P s g x start last := by
  apply h
  rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]

#print axioms visit_at
#print axioms Timeline.index

end CVPRelease.GridFilter
