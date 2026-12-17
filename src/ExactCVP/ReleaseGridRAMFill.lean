import ExactCVP.ReleaseGridRAMStore

/-! # The increasing fill loop and its physical sequence of stores -/

namespace CVPRelease.GridRAM

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis)
open scoped RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open Edge (ExactRun Observed Log)
open Chunks (indirect blockLog)

variable {W : Window} {s u : Memory} {m n g d j i a : ℕ} {q : Grid.Width}

theorem Header.keep {l : ℕ} (h : Header m n g s) (high : 257 < d)
    (fr : SameOutside (fillWrites d l) s u) : Header m n g u := by
  have eq (a : ℕ) (lo : a ≤ 32 ∨ a = 37) : u a = s a := fr _ (by rw [mem_fill]; omega)
  exact ⟨(eq 25 (by decide)).trans h.size, (eq 26 (by decide)).trans h.denom,
    (eq 27 (by decide)).trans h.exp, (eq 28 (by decide)).trans h.height,
    (eq 29 (by decide)).trans h.length, (eq 30 (by decide)).trans h.transitions,
    (eq 37 (by decide)).trans h.one, (eq 21 (by decide)).trans h.seed,
    (eq 31 (by decide)).trans h.mulNum, (eq 32 (by decide)).trans h.mulDen⟩

/-- With j transitions left, the current pair is already in the output.
The cursor is one pair ahead of the current register values. -/
structure Filling (m n g d j : ℕ) (s : Memory) : Prop where
  header : Header m n g s
  le : j ≤ last m n g
  cur : Cursor (d+2*(last m n g-j+1)) j (term m n g (last m n g-j)) s
  done : ∀ k ≤ last m n g-j, PairAt s (d+2*k) (term m n g k)

theorem Filling.control (high : 257 < d) (h : Filling m n g d j s) :
    Filling m n g d j (s.update ctl 1) := by
  refine ⟨h.header.keep (l := count m n g) high
    ((SameOutside.refl _ s).update (by simp [fillWrites, show ctl = 256 from rfl]) 1), h.le, ?_, ?_⟩
  · constructor <;> simp [Finsupp.update_apply, show ctl = 256 from rfl, h.cur.left,
      h.cur.ptr, h.cur.num, h.cur.den]
  · intro k hk
    have h₁ : d+2*k ≠ 256 := by omega
    have h₂ : d+2*k+1 ≠ 256 := by omega
    simpa [PairAt, Finsupp.update_apply, show ctl = 256 from rfl, h₁, h₂] using h.done k hk

theorem cursor_sub {l : ℕ} : cursorWrites ⊆ fillWrites d l := by
  intro a ha
  rw [mem_fill]
  simp only [cursorWrites, Finset.mem_insert, Finset.mem_singleton] at ha
  omega

theorem emit_sub {l : ℕ} (hi : i < l) : ({34,d+2*i,d+2*i+1} : Finset ℕ) ⊆ fillWrites d l := by
  intro a ha
  rw [mem_fill]
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  omega

/-- Shared proof for the seed and every successor, with a narrow frame on
this store so the earlier pairs remain available for the next iteration. -/
theorem issue {t : Text} {k : ℕ} (high : 257 < d) (top : d+2*count m n g ≤ W.hi)
    (fit : wordBound m n g ≤ W.width) (head : Header m n g s)
    (sum : i+j = last m n g)
    (prev : ∀ b < i, PairAt s (d+2*b) (term m n g b))
    (direct : Observed t s (List.replicate k none))
    (start : ∃ v, ExactRun W t s v k cursorWrites ∧ Cursor (d+2*i) j (term m n g i) v) :
    (∃ u, ExactRun W (.seq t (block emitOps)) s u (k+4) (fillWrites d (count m n g)) ∧
      Filling m n g d j u) ∧
    Observed (.seq t (block emitOps)) s
      (List.replicate k none ++ emitLog (d+2*i) (term m n g i)) := by
  obtain ⟨v, path, cur⟩ := start
  have hi : i ≤ last m n g := by omega
  have pos : 257 < d+2*i := by omega
  have endp : d+2*i+2 ≤ W.hi := by unfold count at top; omega
  have one := (path.frame 37 (by decide)).trans head.one
  obtain ⟨⟨u, store, next, pair⟩, obs⟩ := emit_exact pos endp one cur
    ((term_fits hi).1.trans fit) ((term_fits hi).2.trans fit)
  have all := (path.enlarge cursor_sub).seq (store.enlarge (emit_sub (Nat.lt_succ_of_le hi)))
  refine ⟨⟨u, all, head.keep high all.frame, by omega, ?_, ?_⟩,
    direct.seq path (List.length_replicate ..) obs⟩
  · rw [show last m n g - j = i by omega, show d+2*(i+1) = d+2*i+2 by omega]
    exact next
  · intro b hb
    by_cases eq : b = i
    · subst b
      exact pair
    have fr := frame_union_trans path.frame store.frame
    have keep (a : ℕ) (lo : d ≤ a) (lt : a < d+2*i) : u a = s a := by
      apply fr
      simp only [cursorWrites, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      omega
    exact ⟨(keep _ (by omega) (by omega)).trans (prev b (by omega)).1,
      (keep _ (by omega) (by omega)).trans (prev b (by omega)).2⟩

def firstLog (m n g d : ℕ) : Log := List.replicate 4 none ++ emitLog d (term m n g 0)

def moreLog (m n g d : ℕ) (j : Fin (last m n g)) : Log :=
  let i := last m n g - j.val
  List.replicate 3 none ++ emitLog (d+2*i) (term m n g i)

def fillLog (m n g d : ℕ) : Log :=
  firstLog m n g d ++ Edge.loopLog (moreLog m n g d) (last m n g) le_rfl

theorem first_exact (high : 257 < d) (top : d+2*count m n g ≤ W.hi)
    (fit : wordBound m n g ≤ W.width) (head : Header m n g s) (dst : s 212 = (d : ℤ)) :
    (∃ u, ExactRun W firstPair s u 8 (fillWrites d (count m n g)) ∧
      Filling m n g d (last m n g) u) ∧ Observed firstPair s (firstLog m n g d) :=
  issue (t := block beginOps) (k := 4) (i := 0) high top fit head (zero_add _)
    (fun _ hk => False.elim (Nat.not_lt_zero _ hk))
    (Observed.ops _ (by simp [beginOps, Named.Op.lower]) rfl)
    (begin_exact high top fit head dst)

theorem more_exact (high : 257 < d) (top : d+2*count m n g ≤ W.hi)
    (fit : wordBound m n g ≤ W.width) (hj : j < last m n g) (h : Filling m n g d (j+1) s) :
    (∃ u, ExactRun W morePair s u 7 (fillWrites d (count m n g)) ∧
      Filling m n g d j u) ∧ Observed morePair s (moreLog m n g d ⟨j,hj⟩) := by
  have step := advance_exact (by omega : 256 < W.hi)
    (by unfold count at top; omega : j+1 ≤ W.hi) fit h.header (Nat.sub_le _ _) h.cur
  rw [show last m n g-(j+1)+1 = last m n g-j by omega] at step
  exact issue (t := block advanceOps) (k := 3) (i := last m n g-j)
    high top fit h.header (by omega) (fun b hb => h.done b (by omega))
    (Observed.ops _ (by simp [advanceOps, Named.Op.lower]) rfl) step

theorem fillLog_length (m n g d : ℕ) :
    (fillLog m n g d).length = fillTicks (last m n g) := by
  rw [fillLog, List.length_append, Edge.loopLog_length (ticks := 7) (fun _ => rfl)]
  rfl

/-- There are exactly two multiplications for each of the remaining positions. -/
theorem fill_exact (high : 257 < d) (top : d+2*count m n g ≤ W.hi)
    (fit : wordBound m n g ≤ W.width) (head : Header m n g s) (dst : s 212 = (d : ℤ)) :
    (∃ u, ExactRun W fillText s u (fillTicks (last m n g)) (fillWrites d (count m n g)) ∧
      Filling m n g d 0 u) ∧ Observed fillText s (fillLog m n g d) := by
  obtain ⟨⟨v, path, init⟩, obs⟩ := first_exact high top fit head dst
  have step := fun j s hj (h : Filling m n g d (j+1) s) => (more_exact high top fit hj h).1
  have ctr := fun j s (h : Filling m n g d j s) => h.cur.left
  have stable := fun j s (h : Filling m n g d j s) => h.control high
  obtain ⟨u, loop, done, _⟩ := ExactRun.countdown (r := r[33]) (I := Filling m n g d)
    (by change 256 < W.hi; omega) (by simp [fillWrites, show ctl = 256 from rfl])
    (by unfold count at top; omega) ctr stable step init
  refine ⟨⟨u, path.seq loop, done⟩, obs.seq path rfl ?_⟩
  exact Observed.countdown (reg := r[33]) (I := Filling m n g d)
    (f := moreLog m n g d) (fun _ => rfl) ctr stable step
    (fun j _ h => (more_exact high top fit j.isLt h).2) init

theorem fill_run (high : 257 < d) (top : d+2*count m n g ≤ W.hi)
    (fit : wordBound m n g ≤ W.width) (head : Header m n g s) (dst : s 212 = (d : ℤ)) :
    Runs W fillText s (fillTicks (last m n g)) (fillWrites d (count m n g)) (Filling m n g d 0) := by
  obtain ⟨u, path, done⟩ := (fill_exact high top fit head dst).1
  exact path.runs done

#print axioms fillText
#print axioms fill_exact

end CVPRelease.GridRAM
