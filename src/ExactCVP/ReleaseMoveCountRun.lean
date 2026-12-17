import ExactCVP.ReleaseMoveCountText

/-! # End-to-end execution with a complete trace of indirect accesses -/

namespace CVPRelease.MoveCount

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis)
open CVP.Parameters (Schedule hot)
open Grid (entryBits)
open GridRAM (fields)
open scoped RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

open GridRAM (Traffic Args dest)
variable {W : Window} {s v : Memory} {m n p w : ℕ} {A : Basis m n} {c : Schedule}

structure Measured (A : Basis m n) (p : ℕ) (s : Memory) : Prop where
  args : Args m n (p+2) (dest m n p) s
  width : s 24 = (entryBits A : ℤ)
  sum : s 35 = (magnitude (fields A) : ℤ)

theorem read_traffic (high : 257 < p) (top : dest m n p ≤ W.hi)
    (fit : m+n+w+2 ≤ (W.env 0).width) (hw : (Spec.svpBits A).length ≤ w)
    (input : Input A c p s) :
    Traffic W readText s (8+scanTicks m n w) readWrites (Measured A p) (schedule A p) := by
  obtain ⟨rows, cols, data⟩ := GridRAM.basis_words.mp input.data
  have start := GridRAM.descriptor_traffic high top (by omega : m+n ≤ (W.env 0).width)
    input.base rows cols
  refine start.seq (F := scanWrites) (l := scanTicks m n w)
    (fs := GridRAM.reads (p+2) (fields A)) ?_
  intro u f args
  have kept : WordsAt u (p+2) (fields A) := by
    apply wordsAt_frame data f
    apply Finset.disjoint_left.mpr
    intro a ha hb
    simp only [GridRAM.descriptorWrites, Finset.mem_insert, Finset.mem_singleton] at ha
    rw [mem_rg] at hb
    omega
  apply (scan_traffic A (by omega : 257 < p+2) top fit hw args kept).mono
    (Finset.Subset.refl _) le_rfl
  rintro v fr ⟨width, total⟩
  exact ⟨⟨(fr 210 (by decide)).trans args.rows, (fr 213 (by decide)).trans args.cols,
    (fr 211 (by decide)).trans args.src, (fr 212 (by decide)).trans args.dest⟩, width, total⟩

theorem arithmetic_run (room : 256 < W.hi) (hw : (Spec.svpBits A).length ≤ w)
    (fit : wordBudget m n w c.q.size ≤ (W.env 0).width)
    (divisor : s 214 = (c.q : ℤ)) (h : Measured A p s) :
    Runs W arithmetic s (arithmeticTicks m n w) arithmeticWrites (Arithmetic A c) := by
  have base := budget_basic m n w
  have cap := h_le A hw
  unfold wordBudget at fit
  have small : m+n+(Spec.svpBits A).length+2 ≤ (W.env 0).width := by omega
  have medium : 2*uBound m n w ≤ (W.env 0).width := by omega
  have large : 4*Moves.height A (Moves.gridExponent A)+132*n+c.q.size+51 ≤
      (W.env 0).width := by omega
  refine (length_run A room small h.args.rows h.args.cols h.sum).seq
    (j := 26+(13*hBound m n w+792*n+38)) (F := heightWrites ∪ countWrites) ?_
  intro u f l
  have col := (f 213 (by decide)).trans h.args.cols
  refine (height_run A room medium hw ((f 210 (by decide)).trans h.args.rows)
    col ((f 24 (by decide)).trans h.width) l.encoded).seq
      (j := 13*hBound m n w+792*n+38) (F := countWrites) ?_
  intro v g hi
  have path := count_run c room large ((g 213 (by decide)).trans col)
    ((g 214 (by decide)).trans ((f 214 (by decide)).trans divisor)) hi.height
  apply path.mono (Finset.Subset.refl _) (by omega)
  intro z r counts
  have back := frame_union_trans g r
  exact ⟨⟨(back 238 (by decide)).trans l.total, (back 237 (by decide)).trans l.encoded⟩,
    ⟨(r 25 (by decide)).trans hi.width, (r 230 (by decide)).trans hi.exponent,
      (r 231 (by decide)).trans hi.height⟩, counts⟩

theorem direct_seq {t u : Text}
    (ht : ∀ pc, (GridRAM.image t pc).all GridRAM.direct = true)
    (hu : ∀ pc, (GridRAM.image u pc).all GridRAM.direct = true) (pc : ℕ) :
    (GridRAM.image (.seq t u) pc).all GridRAM.direct = true := by
  have eq : GridRAM.image (.seq t u) pc =
      GridRAM.image t pc ++ GridRAM.image u (pc+(lowered t).size) :=
    LinftySVP.Algorithm.Structured.fragment_seq ..
  rw [eq, List.all_append, ht, hu, Bool.and_self]

theorem arithmetic_direct (pc : ℕ) : (GridRAM.image arithmetic pc).all GridRAM.direct = true :=
  direct_seq (t := lengthText) (fun _ => rfl)
    (direct_seq (t := heightText) (u := countText) (fun _ => rfl) (fun _ => rfl)) pc

theorem traffic_in (high : 257 < p) (top : dest m n p ≤ W.hi)
    (fit : wordBudget m n w c.q.size ≤ W.width)
    (hw : (Spec.svpBits A).length ≤ w) (input : Input A c p s) :
    Traffic W text s (ticks m n w) writes (Result A c p) (schedule A p) := by
  have wide : wordBudget m n w c.q.size ≤ (W.env 0).width :=
    fit.trans (by simp [Window.env]; omega)
  have small : m+n+w+2 ≤ (W.env 0).width := by
    have := budget_basic m n w
    unfold wordBudget at wide
    omega
  have room : 256 < W.hi := by unfold dest at top; omega
  rw [← List.append_nil (schedule A p)]
  refine (read_traffic high top small hw input).seq (F := arithmeticWrites)
    (l := arithmeticTicks m n w) ?_
  intro v f meas
  have div := (f 214 (by decide)).trans input.divisor
  have path := arithmetic_run room hw wide div meas
  apply Traffic.of_direct _ arithmetic_direct
  apply path.result
  intro z g h
  exact ⟨input.keep high (frame_union_trans f g),
    ⟨(g 210 (by decide)).trans meas.args.rows, (g 213 (by decide)).trans meas.args.cols,
      (g 211 (by decide)).trans meas.args.src, (g 212 (by decide)).trans meas.args.dest⟩,
    (g 35 (by decide)).trans meas.sum, h⟩

/-- The only reads by address are the two header words followed by the
descending list of entry words. There are no indirect stores. -/
theorem traffic (high : 257 < p) (input : Input A c p s) :
    let w := (Spec.svpBits A).length
    Traffic (window m n w c.q.size p) text s (ticks m n w) writes (Result A c p)
      (schedule A p) :=
  traffic_in high le_rfl le_rfl le_rfl input

/-- Composable machine execution. The width, schedule and loop counts
do not occur in the precondition. -/
theorem runs (high : 257 < p) (input : Input A c p s) :
    let w := (Spec.svpBits A).length
    Runs (window m n w c.q.size p) text s (ticks m n w) writes (Result A c p) := by
  obtain ⟨v, log, path, bound, out, _⟩ := traffic high input
  exact ⟨v, log.length, path.steps, bound, out, path.frame, path.writes⟩

#print axioms read_traffic
#print axioms arithmetic_run
#print axioms traffic
#print axioms runs

end CVPRelease.MoveCount
