import ExactCVP.ReleaseGridFilterVisit

/-! # Loop induction with a precise high write interval -/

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

variable {ys zs : List Width}

theorem changes_inside {e i : ℕ} (lo : b ≤ e) (hi : e+2*i ≤ b+2*j) :
    changes e i ⊆ changes b j := by
  intro r h
  rw [mem_changes] at h ⊢
  exact h.imp_right fun _ => by omega

theorem concat_words {xs zs : List ℤ} (x : WordsAt u b xs) (z : WordsAt u (b+xs.length) zs) :
    WordsAt u b (xs ++ zs) := by
  induction xs generalizing b with
  | nil => simpa using z
  | cons a xs ih =>
    rw [List.cons_append, wordsAt_cons]
    rw [wordsAt_cons] at x
    exact ⟨x.1, ih x.2 (by rw [List.length_cons, show b+(xs.length+1) = b+1+xs.length by omega] at z; exact z)⟩

theorem append_table (first : WordsAt u b (pack ys))
    (second : WordsAt v (b+2*ys.length) (pack zs))
    (hb : 257 ≤ b) (f : SameOutside (changes (b+2*ys.length) zs.length) u v) :
    WordsAt v b (pack (ys ++ zs)) := by
  have stay : WordsAt v b (pack ys) := by
    apply wordsAt_frame first f
    apply Finset.disjoint_left.mpr
    intro i hi mem
    rw [mem_rg, GridRAM.pack_length] at mem
    rw [mem_changes] at hi
    rcases hi with hit | hit
    · have := scratch_bound hit
      omega
    · omega
  rw [show pack (ys ++ zs) = pack ys ++ pack zs by simp [pack]]
  have tail : WordsAt v (b+(pack ys).length) (pack zs) := by
    rw [GridRAM.pack_length]
    exact second
  exact concat_words stay tail

theorem next_source (l : Layout a p b n (q :: qs).length)
    (src : Source a C p (q :: qs) u) (fr : SameOutside (changes b j) u v) :
    Source a C (p+2) qs (v.update ctl 1) :=
  (src.frame l ((fr.update (ctrl ..) 1).mono (Finset.subset_insert _ _))).split.2

/-- Every nonempty suffix takes the positive guard, visits the shared
search site once, pays for the back edge, and continues after the
newly written segment. The empty suffix just pays the three exit steps. -/
theorem scan_exact (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (hn : 0 < n) (l : Room W a (cache D X y) p b k d qs) (pos : Positive qs)
    (src : Source a (cache D X y) p qs u) (c : Cursor p qs.length b k d u) :
    Exact W scan u (elapsed A d qs + 3) (changes b (accepted A d qs).length)
      (Advanced (p+2*qs.length) 0 b k d (accepted A d qs)) := by
  have wd : bits (u 113) ≤ (W.env 0).width := by
    rw [c.left]
    have := l.capacity
    exact address_word (by omega)
  induction qs generalizing u p b k with
  | nil =>
    have off : ¬0 < u 113 := by rw [c.left]; simp
    exact ⟨_, Steps.whileDone (r := r[113]) off l.top wd,
      ⟨c.transfer, by simp [pack, accepted]⟩,
      (SameOutside.refl _ _).update (ctrl ..) 1, prefixIn_whileDone off (ctrl ..)⟩
  | cons q qs ih =>
    have on : 0 < u 113 := by rw [c.left]; simp
    obtain ⟨v, one, out, fr, pre⟩ := visit_exact rep full hn l
      (pos q List.mem_cons_self) src c
    have next := l.next (piece_le A d q)
    have cur := (out.transfer l.lay.high).cursor
    have data := next_source l.lay src fr
    have good : Positive qs := fun x hx => pos x (List.mem_cons_of_mem _ hx)
    have word : bits ((v.update ctl 1) 113) ≤ (W.env 0).width := by
      rw [cur.left]
      have := next.capacity
      exact address_word (by omega)
    obtain ⟨z, rest, done, g, wr⟩ := ih next good data cur word
    rw [accepted_cons, List.length_append, elapsed, Nat.add_assoc _ (elapsed A d qs) 3]
    have left : changes b (piece A d q).length ⊆
        changes b ((piece A d q).length + (accepted A d qs).length) :=
      changes_inside le_rfl (by omega)
    have right : changes (b+2*(piece A d q).length) (accepted A d qs).length ⊆
        changes b ((piece A d q).length + (accepted A d qs).length) :=
      changes_inside (by omega) (by omega)
    refine ⟨z, Steps.whileMore (r := r[113]) on l.top wd one rest,
      ⟨?_, append_table (out.transfer l.lay.high).table done.table l.lay.high g⟩,
      ((fr.update (ctrl ..) 1).mono left).trans (g.mono right),
      prefixIn_whileMore on (ctrl ..) one (prefixIn_mono pre left) (prefixIn_mono wr right)⟩
    rw [List.length_cons, List.length_append]
    convert done.cursor using 1 <;> omega

#print axioms append_table
#print axioms scan_exact

end CVPRelease.GridFilter
