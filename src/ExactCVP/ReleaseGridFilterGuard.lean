import ExactCVP.ReleaseGridFilterCost

/-! # Chronological loop arrivals indexed by consumed prefixes -/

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

def guardClock (A : Basis m n) (d : ℕ) (xs : List Width) := 9 + elapsed A d xs
def callClock (A : Basis m n) (d : ℕ) (xs : List Width) := guardClock A d xs + (1+7)
def returnClock (A : Basis m n) (d : ℕ) (xs : List Width) (q : Width) :=
  callClock A d xs + searchSteps A q

theorem elapsed_append (A : Basis m n) (d : ℕ) (xs ys : List Width) :
    elapsed A d (xs ++ ys) = elapsed A d xs + elapsed A d ys := by
  induction xs with
  | nil => simp [elapsed]
  | cons x xs ih => simp only [List.cons_append, elapsed, ih, Nat.add_assoc]

theorem clock_next (A : Basis m n) (d : ℕ) (xs : List Width) (q : Width) :
    guardClock A d (xs ++ [q]) = guardClock A d xs + (1+(visitSteps A d q+2)) := by
  rw [guardClock, elapsed_append, elapsed, elapsed, guardClock]
  omega

theorem clock_order (A : Basis m n) (d : ℕ) (xs : List Width) (q : Width) (ys : List Width) :
    guardClock A d xs < callClock A d xs ∧ callClock A d xs < returnClock A d xs q ∧
    returnClock A d xs q + 1 < guardClock A d (xs ++ [q]) ∧
    guardClock A d (xs ++ [q]) < fuel A d (xs ++ q :: ys) := by
  rw [clock_next, fuel, elapsed_append, elapsed]
  unfold returnClock callClock guardClock visitSteps searchSteps
  omega

theorem clock_strict (A : Basis m n) (d : ℕ) (xs : List Width) (q : Width) (ys : List Width) :
    returnClock A d xs q < callClock A d (xs ++ q :: ys) := by
  unfold returnClock callClock guardClock
  rw [elapsed_append, elapsed, visitSteps]
  omega

def dest (A : Basis m n) (b d : ℕ) (xs : List Width) := b+2*(accepted A d xs).length

/-- The loop head includes both the source still to be read and the
entire accepted prefix already in high memory. -/
structure Head (W : Window) (a : ℕ) (C : Cache n) (A : Basis m n) (p b d : ℕ)
    (xs ys : List Width) (P : Program) (s g : State) : Prop where
  reached : run P (guardClock A d xs) s = PMF.pure g
  pc : g.pc = s.pc + 9
  live : g.halted = false
  room : Room W a C (p+2*xs.length) (dest A b d xs) (accepted A d xs).length d ys
  source : Source a C (p+2*xs.length) ys g.mem
  cursor : Cursor (p+2*xs.length) ys.length (dest A b d xs) (accepted A d xs).length d g.mem
  table : WordsAt g.mem b (pack (accepted A d xs))
  high : 257 ≤ b

theorem Head.body (h : Head W a C A p b d xs (q :: ys) P s g)
    (code : At P s.pc (program s.pc)) :
    let x := testState 113 (g.pc+3) g
    run P 1 g = PMF.pure x ∧ x.pc = g.pc+3 ∧
      At P x.pc (fragment ctl (lowered visit) x.pc) ∧
      At P (x.pc+(lowered visit).size) [.const ctl 1, .jmpPos ctl g.pc] := by
  intro x
  have loc : At P s.pc (fragment ctl (lowered text) s.pc) := code
  have loopAt : At P g.pc (fragment ctl (.whilePos 113 (lowered visit)) g.pc) := by
    rw [h.pc]
    exact loc.second.first
  obtain ⟨test, _, bodyAt, back⟩ := loopAt.whileParts
  have on : 0 < g.mem 113 := by rw [h.cursor.left]; simp
  have pc : x.pc = g.pc+3 := by simp [x, LinftySVP.Algorithm.Structured.testState_pc, on]
  refine ⟨LinftySVP.Layered.test_run h.live test, pc, ?_, ?_⟩
  · rw [pc]; exact bodyAt
  · rw [pc]; exact back

theorem accepted_snoc (A : Basis m n) (d : ℕ) (xs : List Width) (q : Width) :
    accepted A d (xs ++ [q]) = accepted A d xs ++ piece A d q := by
  rw [accepted, List.filter_append]
  exact congrArg (List.append (accepted A d xs)) (by
    change accepted A d [q] = _
    rw [accepted_cons]
    simp [accepted])

theorem Head.next (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (hn : 0 < n) (h : Head W a (cache D X y) A p b d xs (q :: ys) P s g)
    (pos : 0 < q.1 ∧ 0 < q.2) (code : At P s.pc (program s.pc)) :
    ∃ v, Head W a (cache D X y) A p b d (xs ++ [q]) ys P s v := by
  obtain ⟨start, posX, atX, edge⟩ := h.body code
  let x := testState 113 (g.pc+3) g
  obtain ⟨u, step, out, fr, _⟩ := visit_exact rep full hn h.room pos h.source h.cursor
  obtain ⟨z, mem, pc, live, go⟩ := step x rfl
  subst u
  have backAt : At P z.pc [.const ctl 1, .jmpPos ctl g.pc] := pc.symm ▸ edge
  let v := transfer ctl g.pc z
  have memV : v.mem = z.mem.update ctl 1 := LinftySVP.Algorithm.Structured.transfer_mem ..
  have move := (go P rfl atX _ le_rfl).run
  have runV : run P (guardClock A d (xs ++ [q])) s = PMF.pure v := by
    rw [clock_next, run_add, h.reached, PMF.pure_bind, run_add, start, PMF.pure_bind,
      run_add, move, PMF.pure_bind]
    exact run_transfer P _ _ _ (live rfl) backAt
  have top := out.transfer h.room.lay.high
  have frame := fr.update (ctrl ..) 1
  have table := append_table h.table top.table h.high frame
  have room := h.room.next (piece_le A d q)
  have src := next_source h.room.lay h.source fr
  refine ⟨v, runV, (LinftySVP.Algorithm.Structured.transfer_pc ..).trans h.pc, rfl,
    ?_, ?_, ?_, ?_, h.high⟩
  · simp only [dest, accepted_snoc, List.length_append, List.length_singleton]
    unfold dest at room
    convert room using 1
    omega
  · rw [memV, List.length_append, List.length_singleton]
    exact src
  · simp only [memV, dest, accepted_snoc, List.length_append, List.length_singleton]
    have cur := top.cursor
    unfold dest at cur
    convert cur using 1
    omega
  · rw [memV, accepted_snoc]
    exact table

theorem head_at (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (hn : 0 < n) (room : Room W a (cache D X y) p b 0 d (xs ++ ys))
    (pos : Positive (xs ++ ys)) (input : Input a (cache D X y) p b d (xs ++ ys) s.mem)
    (live : s.halted = false) (code : At P s.pc (program s.pc)) :
    ∃ g, Head W a (cache D X y) A p b d xs ys P s g := by
  induction xs using List.reverseRecOn generalizing ys with
  | nil =>
    obtain ⟨u, init, ⟨c, _⟩, f, _⟩ := init_exact room input
    obtain ⟨g, mem, pc, running, go⟩ := init s rfl
    subst u
    have loc : At P s.pc (fragment ctl (lowered text) s.pc) := code
    exact ⟨g, (go P live loc.first _ le_rfl).run, pc, running live, room,
      input.src.frame room.lay f, c, by simp [accepted, pack], room.lay.high⟩
  | append_singleton xs q ih =>
    rw [List.append_assoc, List.singleton_append] at room pos input
    obtain ⟨g,h⟩ := ih room pos input
    exact h.next rep full hn (pos q (by simp)) code

#print axioms clock_order
#print axioms Head.next
#print axioms head_at

end CVPRelease.GridFilter
