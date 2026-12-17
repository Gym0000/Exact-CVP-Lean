import ExactCVP.ReleaseRouteTapeEmit

/-!
# Chronological list decoding

The induction is on the physical countdown. Its recursive call consumes
the low prefix of the original tape, with both output bases advanced by
one cell. Consequently its write frame protects the two head results.
-/

namespace CVPRelease.RouteTape

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open TapeRAM (Resident Reads readsIn sources Accesses)
open Front (Bits cut number readDigit readRecord readList recordBits recordBits_eq)
open LinftySVP.Algorithm.Structured.Op renaming instruction → opInstr, eval → opEval,
  writeAddress → opWrite
open LinftySVP.Algorithm renaming bits → wordBits, addressBits → addrBits, Memory → Mem
open CVP.PairStream (Record)

variable {W : Window} {m v : Mem} {q d e L B p k u N : ℕ} {α : Type}

/-- Absolute address of the mark for zero-based chronological index i. -/
def markStart (q L u i : ℕ) := q + L*(u-1-i)

/-- Consecutive integer paths and their corresponding original mark starts. -/
structure Decoded (v : Mem) (q d e L u : ℕ) (xs : List (Record N α)) : Prop where
  length : xs.length = u
  paths : WordsAt v d (xs.map fun x => (RouteWord.route x : ℤ))
  marks : ∀ i < u, v (e+i) = (markStart q L u i : ℤ)
  start : v 20 = (q : ℤ)
  done : v 27 = 0
  pathEnd : v 28 = (↑(d+u : ℕ) : ℤ)
  markEnd : v 29 = (↑(e+u : ℕ) : ℤ)
  control : v ctl = 1

theorem Decoded.get {xs : List (Record N α)} (s : Decoded v q d e L u xs)
    (i : ℕ) (hi : i < u) :
    v (d+i) = (RouteWord.route (xs.get ⟨i, s.length.symm ▸ hi⟩) : ℤ) ∧
    v (e+i) = (markStart q L u i : ℤ) := by
  refine ⟨?_, s.marks i hi⟩
  rw [List.get_eq_getElem, wordsAt_get s.paths i (by rw [List.length_map, s.length]; exact hi), List.getElem_map]

theorem Decoded.cons {xs : List (Record N α)} {x : Record N α}
    (h : Decoded v q (d+1) (e+1) L u xs)
    (word : v d = (RouteWord.route x : ℤ)) (mark : v e = (↑(q+L*u : ℕ) : ℤ)) :
    Decoded v q d e L (u+1) (x::xs) := by
  refine ⟨by rw [List.length_cons, h.length], wordsAt_cons.mpr ⟨word, h.paths⟩,
    ?_, h.start, h.done, ?_, ?_, h.control⟩
  · rintro (_ | i) hi
    · simpa [markStart] using mark
    · rw [show e+(i+1) = e+1+i by omega, h.marks i (by omega), markStart, markStart,
        show u-1-i = u+1-1-(i+1) by omega]
  · rw [h.pathEnd, show d+1+u = d+(u+1) by omega]
  · rw [h.markEnd, show e+1+u = e+(u+1) by omega]

theorem loop_succ (p k u : ℕ) :
    loopTicks p k (u+1) = 1 + (recordTicks p k + 5) + 2 + loopTicks p k u := by
  rw [loopTicks, loopTicks, Nat.succ_mul]
  omega

theorem loop_exact (f : Bits B → α) {t : Bits (recordBits B p k*u)}
    (lay : Layout q d e (recordBits B p k) u) (h : Room W q d e B p k u)
    (cur : Pending m q d e B p k u) (tags : TaggedOn m q t (listCells q B p k u)) :
    ∃ v, Checked W loopText m v (loopTicks p k u) (listWrites d e u) (listCells q B p k u) ∧
      Decoded v q d e (recordBits B p k) u (readList (readRecord p f k) u t) := by
  induction u generalizing m d e with
  | zero =>
    have room := lay.source.trans_le ((Nat.le_add_right ..).trans h.tape)
    have ctrl : ctl ∈ listWrites d e 0 := work_sub (by decide)
    have off : m 27 = 0 := by simpa using cur.count
    rw [show loopTicks p k 0 = 3 by simp [loopTicks], readList]
    refine ⟨_, Checked.done (r := 27) room ctrl off, rfl, wordsAt_nil _ _,
      fun i hi => (Nat.not_lt_zero i hi).elim, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp [Finsupp.update_apply, show ctl = 256 from rfl, cur.stop, off,
      cur.paths, cur.marks]
  | succ u ih =>
    let L := recordBits B p k
    have room := lay.source.trans_le ((Nat.le_add_right ..).trans h.tape)
    have ctrl : ctl ∈ listWrites d e (u+1) := work_sub (by decide)
    have count : u < W.hi := (Nat.le_add_left (u+1) d).trans h.paths
    have sub : listCells q B p k u ⊆ listCells q B p k (u+1) := by
      rw [listCells]; exact Finset.subset_union_right
    have head : routeCells (q+L*u) B p k ⊆ listCells q B p k (u+1) := by
      rw [listCells]; exact Finset.subset_union_left
    have high := TaggedOn.high (a := L) (b := L*u) tags head
    obtain ⟨s, body, word, mark, next⟩ := body_exact f lay h cur high
    have fr := body.frame.update ctrl 1
    have low := TaggedOn.low (a := L) (b := L*u) tags sub
    have keep := low.keep (v := s.update ctl 1) (fun x hx =>
      lay.preserve fr x (rg_mono (Nat.mul_le_mul_left L (Nat.le_succ u)) hx))
    obtain ⟨z, tail, result⟩ := ih lay.tail h.tail next keep
    obtain ⟨left, right⟩ := lay.first_free
    rw [loop_succ, readList]
    exact ⟨z, Checked.more (r := 27) room ctrl cur.count count body (tail.mono tail_sub sub),
      result.cons ((tail.frame d left).trans word) ((tail.frame e right).trans mark)⟩

/-- The complete list decoder including end computation and the failed
final guard. No hypothesis about an output word occurs at entry. -/
theorem list_exact (f : Bits B → α) {t : Bits (recordBits B p k*u)}
    (lay : Layout q d e (recordBits B p k) u) (h : Room W q d e B p k u)
    (args : Args m q d e B p k u) (tags : TaggedOn m q t (listCells q B p k u)) :
    ∃ v, Checked W listText m v (listTicks p k u) (listWrites d e u) (listCells q B p k u) ∧
      Decoded v q d e (recordBits B p k) u (readList (readRecord p f k) u t) := by
  obtain ⟨s, setup, cur⟩ := setup_exact (R := listCells q B p k u) lay h args
  have first := setup.mono (work_sub (d := d) (e := e) (u := u)) (Finset.Subset.refl _)
  obtain ⟨v, loop, result⟩ := loop_exact f lay h cur (tags.keep (lay.preserve first.frame))
  exact ⟨v, first.seq loop, result⟩

/-- Direct library contract, preserving both the original resident tape
and all seven argument registers in the actual returning memory. -/
theorem list_runs (f : Bits B → α) {t : Bits (recordBits B p k*u)}
    (lay : Layout q d e (recordBits B p k) u) (h : Room W q d e B p k u)
    (args : Args m q d e B p k u) (tags : Resident m q t) :
    Runs W listText m (listTicks p k u) (listWrites d e u) (fun v =>
      Decoded v q d e (recordBits B p k) u (readList (readRecord p f k) u t) ∧
      Args v q d e B p k u ∧ Resident v q t) := by
  obtain ⟨v, path, result⟩ := list_exact f lay h args (tagged_on tags)
  refine path.toExactRun.runs ⟨result, args.keep lay path.frame, ?_⟩
  intro i
  exact (lay.preserve path.frame _ (mem_rg.mpr ⟨by omega, by omega⟩)).trans (tags i)

#print axioms loop_exact
#print axioms list_exact
#print axioms list_runs

end CVPRelease.RouteTape
