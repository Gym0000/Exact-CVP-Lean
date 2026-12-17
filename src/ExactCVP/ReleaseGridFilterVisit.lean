import ExactCVP.ReleaseGridFilterEmit

/-! # One measured search and its conditional append -/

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

def piece (A : Basis m n) (d : ℕ) (q : Width) : List Width := if keep A d q then [q] else []

theorem piece_le (A : Basis m n) (d : ℕ) (q : Width) : (piece A d q).length ≤ 1 := by
  unfold piece
  split <;> simp

theorem accepted_cons (A : Basis m n) (d : ℕ) (q : Width) (qs : List Width) :
    accepted A d (q :: qs) = piece A d q ++ accepted A d qs := by
  simp [accepted, piece, List.filter_cons]
  split <;> rfl

/-- This segment starts at b, after k earlier successes. -/
structure Advanced (p j b k d : ℕ) (ys : List Width) (u : Memory) : Prop where
  cursor : Cursor p j (b+2*ys.length) (k+ys.length) d u
  table : WordsAt u b (pack ys)

theorem Advanced.transfer {ys : List Width} (h : Advanced p j b k d ys u)
    (hb : 257 ≤ b) : Advanced p j b k d ys (u.update ctl 1) := by
  refine ⟨h.cursor.transfer, ?_⟩
  apply wordsAt_frame h.table (SameOutside.update_singleton u ctl 1)
  apply Finset.disjoint_left.mpr
  intro i hi hj
  rw [Finset.mem_singleton] at hi
  rw [mem_rg] at hj
  change i = 256 at hi
  omega

theorem select_exact (l : Room W a C p b k d (q :: qs))
    (c : Cursor (p+2) qs.length b k d u) (num : u 212 = (q.1 : ℤ)) (den : u 213 = (q.2 : ℤ))
    (lo : u 51 = (lower A q : ℤ)) :
    Exact W select u (selectSteps A d q) (changes b (piece A d q).length)
      (Advanced (p+2) qs.length b k d (piece A d q)) := by
  have rank := (lower_le A q).trans l.rank
  have depth := l.depth
  have w₁ : bits (u 117) ≤ (W.env 0).width := by rw [c.threshold]; exact address_word depth
  have w₂ : bits (u 51) ≤ (W.env 0).width := by rw [lo]; exact address_word rank
  let v := u.update 118 (u 117 - u 51)
  have sub (j : ℕ) : Build.Trace W (changes b j) (.atom (.sub r[118] r[117] r[51])) u v 1 :=
    Build.sub_run r[118] r[117] r[51] l.top
      (by change 118 ∈ _; simp [mem_changes, mem_scratch]) w₁ w₂
  have cv : Cursor (p+2) qs.length b k d v := c.frame fun i hi => by
    simp [v, Finsupp.update_apply, show i ≠ 118 by omega]
  have eq : v 118 = ((16*d : ℕ) : ℤ) - lower A q := by simp [v, c.threshold, lo]
  have wd : bits (v 118) ≤ (W.env 0).width :=
    (Nat.size_le_size (show (v 118).natAbs ≤ W.hi by omega)).trans (CenterRAM.addrWord le_rfl)
  unfold selectSteps piece
  split
  · rename_i ok
    have := keep_iff.mp ok
    obtain ⟨z, step, ⟨cur, atPair⟩, fr, pre⟩ := emit_exact l cv
      (by simp [v, Finsupp.update_apply, num]) (by simp [v, Finsupp.update_apply, den])
    have emit : Build.Trace W (changes b 1) (block emitOps) v z 7 := ⟨step, fr, pre⟩
    have tr := (sub 1).seq (emit.ifNonpos (r := r[118]) (a := .skip)
      (show ¬0 < v 118 by omega) l.top wd (ctrl ..))
    have result : Advanced (p+2) qs.length b k d [q] z := by
      refine ⟨cur, ?_⟩
      change WordsAt z b [(q.1 : ℤ), (q.2 : ℤ)]
      rw [wordsAt_cons, wordsAt_cons]
      exact ⟨atPair.1, atPair.2, by simp⟩
    exact ⟨_, tr.steps, result.transfer l.lay.high, tr.frame, tr.writes⟩
  · rename_i no
    have := mt keep_iff.mpr no
    have tr := (sub 0).seq ((Build.Trace.skip W (changes b 0) v).ifPos
      (r := r[118]) (b := block emitOps) (show 0 < v 118 by omega) l.top wd)
    exact ⟨_, tr.steps, ⟨cv, by simp [pack]⟩, tr.frame, tr.writes⟩

theorem Cursor.after_search (c : Cursor p j b k d u) (f : SameOutside WindowStep.searchWrites u v) :
    Cursor p j b k d v := by
  apply c.frame
  intro i hi
  apply f
  intro hit
  have := WindowStep.mem_writes.mp (WindowStep.search_sub hit)
  omega

theorem visit_exact (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (hn : 0 < n) (l : Room W a (cache D X y) p b k d (q :: qs))
    (pos : 0 < q.1 ∧ 0 < q.2) (src : Source a (cache D X y) p (q :: qs) u)
    (c : Cursor p (qs.length+1) b k d u) :
    Exact W visit u (visitSteps A d q) (changes b (piece A d q).length)
      (Advanced (p+2) qs.length b k d (piece A d q)) := by
  apply (fetch_exact l src c).seq (j := searchSteps A q + selectSteps A d q)
    (scratch_sub ..) (Finset.Subset.refl _)
  rintro v _ ⟨cv, input⟩
  have call := WindowStep.search_exact (l.fits q List.mem_cons_self) rep full hn
    l.lay.cacheHigh (Nat.zero_le _) (positive_decode pos) (fraction_val q) input
  apply call.seq (j := selectSteps A d q)
    (Finset.subset_union_left.trans (scratch_sub ..)) (Finset.Subset.refl _)
  intro w f chosen
  exact select_exact l (cv.after_search f) chosen.input.num chosen.input.den (measured chosen)

#print axioms select_exact
#print axioms visit_exact

end CVPRelease.GridFilter
