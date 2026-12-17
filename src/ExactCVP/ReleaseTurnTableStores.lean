import ExactCVP.ReleaseTurnTableHot

/-! # Consecutive stores and the packed prefix invariant -/

namespace CVPRelease.TurnTable

open LinftySVP.Algorithm (Memory bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open scoped RSA.Machine.Primitives
open Edge (ExactRun)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

variable {W : Window} {s u : Memory} {f a n : ℕ}

theorem push_exact (r : Fin 256) (lo : 258 ≤ a) (hi : a < W.hi) (fit : n ≤ W.hi)
    (one : s 20 = 1) (ptr : s 212 = (a:ℤ)) (word : s r.val = (n:ℤ)) :
    ∃ u, ExactRun W (block (pushOps r)) s u 2 {212,a} ∧ u a = (n:ℤ) ∧
      u 212 = ((a+1:ℕ):ℤ) := by
  have wa : addressBits a ≤ (W.env 0).width := address_word hi.le
  have wn : addressBits n ≤ (W.env 0).width := address_word fit
  have unit : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have p : 212 ≠ a := by omega
  have t : 20 ≠ a := by omega
  have safe : safeBlock W (pushOps r) s := by
    simp [pushOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, ptr, word, p, t, one]
    omega
  have wr : writesIn {212,a} (pushOps r) s := by
    simp [pushOps, writesIn, Named.Op.lower, writeAddress, ptr]
  refine ⟨_, ExactRun.ofBlock _ safe wr, ?_⟩
  simp [pushOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, ptr, word,
    p, Ne.symm p, t, one]

theorem emit_exact {r : Request} (lo : 258 ≤ a) (hi : a+3 ≤ W.hi)
    (one : s 20 = 1) (ptr : s 212 = (a:ℤ)) (ready : Ready W r s) :
    ∃ u, ExactRun W emit s u 6 (insert 212 (rg a 3)) ∧
      u 212 = ((a+3:ℕ):ℤ) ∧ WordsAt u a (encode [r]) := by
  obtain ⟨_, p, tag, p1⟩ := push_exact r[23] lo (by omega) ready.kindBound one ptr ready.tag
  have below : ∀ i, i ≤ 25 → i ∉ ({212,a} : Finset ℕ) := by
    intro i h
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have one' := (p.frame 20 (below _ (by decide))).trans one
  have x := (p.frame 24 (below _ (by decide))).trans ready.first
  have y := (p.frame 25 (below _ (by decide))).trans ready.second
  obtain ⟨_, q, first, p2⟩ := push_exact r[24] (by omega) (by omega) ready.xBound one' p1 x
  have one'' := (q.frame 20 (by simp; omega)).trans one'
  have y' := (q.frame 25 (by simp; omega)).trans y
  obtain ⟨u, v, second, p3⟩ := push_exact r[25] (by omega) (by omega) ready.yBound one'' p2 y'
  have sub (b : ℕ) (hb : a ≤ b) (hb' : b < a+3) :
      ({212,b} : Finset ℕ) ⊆ insert 212 (rg a 3) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, mem_rg] at hi ⊢
    omega
  refine ⟨u, ((p.enlarge (sub _ le_rfl (by omega))).seq
    (q.enlarge (sub _ (by omega) (by omega)))).seq (v.enlarge (sub _ (by omega) (by omega))),
    p3, ?_⟩
  change WordsAt u a [(r.kind:ℤ), (r.x:ℤ), (r.y:ℤ)]
  rw [wordsAt_cons, wordsAt_cons, wordsAt_cons]
  refine ⟨?_, ?_, second, wordsAt_nil _ _⟩
  · rw [v.frame a (by simp; omega), q.frame a (by simp; omega), tag]
  · rw [v.frame (a+1) (by simp; omega), first]

theorem join_words {xs ys : List ℤ} (left : WordsAt s a xs)
    (right : WordsAt s (a+xs.length) ys) : WordsAt s a (xs ++ ys) := by
  induction xs generalizing a with
  | nil => simpa using right
  | cons x xs ih =>
    rw [List.cons_append, wordsAt_cons]
    rw [wordsAt_cons] at left
    refine ⟨left.1, ih left.2 ?_⟩
    rw [show a+1+xs.length = a+(x::xs).length by simp; omega]
    exact right

theorem prefix_keep {E : Finset ℕ} {ws : List ℤ} (data : WordsAt s f ws)
    (fr : SameOutside E s u) (no : ∀ i, f ≤ i → i < f+ws.length → i ∉ E) :
    WordsAt u f ws := by
  apply wordsAt_frame data fr
  apply Finset.disjoint_left.mpr
  intro i hi his
  rw [mem_rg] at his
  exact no i his.1 his.2 hi

#print axioms emit_exact
#print axioms encode

end CVPRelease.TurnTable
