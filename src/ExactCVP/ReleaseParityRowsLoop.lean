import ExactCVP.ReleaseParityRowsBlocks

/-! # The suffix invariant and the row-major interpretation of the stores -/

namespace CVPRelease.ParityRows

open LinftySVP.Algorithm (Memory addressBits bits State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives (coinFree)
open Edge (TableAt FitsTable ExactRun)
open Split (IntTable)
open Pilot

open B.HashRAM (work in_work ctrl_work ctl_eq bitsAt flat_bits)

variable {u n b xp w j : ℕ} {W : Window} {s z : Memory} {X : IntTable u n}

/-- Explicit protection of both calling conventions and the high complement. -/
structure Frame (xp u n : ℕ) (s z : Memory) : Prop where
  same : SameOutside (writes xp u n) s z
  args : ∀ a, 100 ≤ a → a ≤ 104 → z a = s a
  desc : ∀ a, 201 ≤ a → a ≤ 213 → z a = s a
  high : ∀ a, 256 < a → (a < xp ∨ xp+u*n ≤ a) → z a = s a

theorem frame_of (hx : 256 < xp) (fr : SameOutside (writes xp u n) s z) :
    Frame xp u n s z := by
  refine ⟨fr, ?_, ?_, ?_⟩ <;> intro a lo hi <;> apply fr <;> rw [mem_writes] <;> omega

theorem Entry.keep (d : Entry b xp X s) (l : Layout W b xp u n)
    (fr : SameOutside (writes xp u n) s z) : Entry b xp X z := by
  have f := frame_of l.dst.high fr
  refine ⟨(f.args 100 (by decide) (by decide)).trans d.rows,
    (f.args 101 (by decide) (by decide)).trans d.columns,
    (f.args 103 (by decide) (by decide)).trans d.source,
    (f.desc 208 (by decide) (by decide)).trans d.dest,
    LabelMaterial.keepTable d.data (Finset.disjoint_union_right.mpr ⟨?_, l.free⟩) fr⟩
  apply Finset.disjoint_left.mpr
  intro a ha hw
  have := l.src.above ha
  rw [in_work] at hw
  omega

/-- All cells at or after the current countdown have their final values. -/
structure Filling (b xp : ℕ) (X : IntTable u n) (j : ℕ) (s : Memory) : Prop where
  entry : Entry b xp X s
  cursor : Cursor j s
  done : ∀ k : Fin (u*n), j ≤ k.val → s (xp+k.val) = X k.divNat k.modNat % 2 + 1

theorem Filling.control (v : Filling b xp X j s) (l : Layout W b xp u n) :
    Filling b xp X j (s.update ctl 1) := by
  have ctrl : ctl ∈ writes xp u n := Finset.mem_union_left _ (ctrl_work _)
  refine ⟨v.entry.keep l ((SameOutside.refl _ s).update ctrl 1), ?_, ?_⟩
  · exact ⟨by simpa [Finsupp.update_apply, ctl_eq] using v.cursor.left,
      by simpa [Finsupp.update_apply, ctl_eq] using v.cursor.one,
      by simpa [Finsupp.update_apply, ctl_eq] using v.cursor.two⟩
  · intro k hk
    have ne : xp+k.val ≠ 256 := (l.dst.slot k).1.ne'
    simpa [Finsupp.update_apply, ctl_eq, ne] using v.done k hk

theorem Filling.step (v : Filling b xp X (j+1) s) (l : Layout W b xp u n)
    (fit : FitsTable w X) (wide : w ≤ (W.env 0).width) (hj : j < u*n) :
    ∃ z, ExactRun W (block cellOps) s z 7 (writes xp u n) ∧ Filling b xp X j z := by
  let i : Fin (u*n) := ⟨j, hj⟩
  obtain ⟨hs, hb⟩ := l.src.slot i
  obtain ⟨hd, hx⟩ := l.dst.slot i
  obtain ⟨z, path, cur, val⟩ := cell_exact hs hd hb hx v.entry.source v.entry.dest v.cursor
    (Edge.tableAt_iff_flat.mp v.entry.data i) ((fit _ _).trans wide)
  have sub : insert (xp+i.val) (work 25) ⊆ writes xp u n :=
    Finset.insert_subset (Finset.mem_union_right _ (LabelMaterial.slot_mem _ i))
      Finset.subset_union_left
  have full := path.enlarge sub
  refine ⟨z, full, v.entry.keep l full.frame, cur, ?_⟩
  intro k hk
  by_cases same : k = i
  · subst k
    exact val
  have ne : k.val ≠ i.val := fun e => same (Fin.ext e)
  have high := (l.dst.slot k).1
  refine (path.frame _ ?_).trans (v.done k (by change k.val ≠ j at ne; omega))
  rw [Finset.mem_insert, in_work]
  omega

theorem start_exact (l : Layout W b xp u n) (d : Entry b xp X s)
    (wide : width u n w ≤ (W.env 0).width) :
    ∃ z, ExactRun W (block initOps) s z 3 (writes xp u n) ∧ Filling b xp X (u*n) z := by
  unfold width at wide
  obtain ⟨z, init, cur⟩ := init_exact l.dst.room (by omega) (by omega) d.rows d.columns
  have path := init.enlarge (show work 25 ⊆ writes xp u n from Finset.subset_union_left)
  exact ⟨z, path, d.keep l path.frame, cur, fun k hk => False.elim (Nat.not_le.mpr k.isLt hk)⟩

theorem join_tagged {ys zs : List Bool} (a : B.Tagged s xp ys)
    (b : B.Tagged s (xp+ys.length) zs) : B.Tagged s xp (ys ++ zs) := by
  intro i
  have hi := i.isLt
  simp only [List.length_append] at hi
  rw [List.get_eq_getElem]
  by_cases left : i.val < ys.length
  · rw [List.getElem_append_left left]
    exact a ⟨i.val, left⟩
  · rw [List.getElem_append_right (by omega)]
    have h := b ⟨i.val-ys.length, by omega⟩
    simp only [List.get_eq_getElem, Nat.add_assoc, Nat.add_sub_of_le (by omega : ys.length ≤ i.val)] at h
    exact h

/-- The converse of the pilot's row extraction, also when each row is empty. -/
theorem tagged_flat_iff {a : Fin u → Fin n → Bool} :
    B.Tagged s xp (B.flat a) ↔ ∀ i, bitsAt s (xp+i.val*n) (a i) := by
  refine ⟨flat_bits, ?_⟩
  intro h
  induction u generalizing xp with
  | zero => simp [B.flat, B.Tagged]
  | succ u ih =>
    rw [B.flat, List.ofFn_succ, List.flatten_cons]
    apply join_tagged
    · have first : bitsAt s xp (a 0) := by simpa using h 0
      intro k
      simpa [List.get_eq_getElem] using first ⟨k.val, by simpa using k.isLt⟩
    · rw [List.length_ofFn]
      apply ih (a := fun t => a t.succ)
      intro i
      simpa [Nat.succ_mul, Nat.add_assoc, Nat.add_comm n] using h i.succ

/-- Besides the list encoding, expose every signed memory equation and the
unchanged source. The final countdown and control are determined as well. -/
structure Result (b xp : ℕ) (X : IntTable u n) (s z : Memory) : Prop where
  frame : Frame xp u n s z
  entry : Entry b xp X z
  words : TableAt z xp (fun i j => X i j % 2 + 1)
  tagged : B.Tagged z xp (B.flat (parities X))
  cursor : Cursor 0 z
  control : z ctl = 1

theorem parity_exact (l : Layout W b xp u n) (d : Entry b xp X s)
    (fit : FitsTable w X) (wide : width u n w ≤ (W.env 0).width) :
    ∃ z, ExactRun W parityText s z (ticks u n) (writes xp u n) ∧ Result b xp X s z := by
  obtain ⟨y, init, start⟩ := start_exact l d wide
  have ctrl : ctl ∈ writes xp u n := Finset.mem_union_left _ (ctrl_work _)
  have ww : w ≤ (W.env 0).width := (le_max_right ..).trans wide
  obtain ⟨z, loop, last, final⟩ := ExactRun.countdown (r := 20) (I := Filling b xp X)
    l.dst.room ctrl l.dst.len (fun _ _ h => h.cursor.left) (fun _ _ h => h.control l)
    (fun _ _ hj h => h.step l fit ww hj) start
  have path := init.seq loop
  have words : TableAt z xp (fun i j => X i j % 2 + 1) :=
    Edge.tableAt_iff_flat.mpr (fun k => last.done k (Nat.zero_le _))
  refine ⟨z, path, frame_of l.dst.high path.frame, last.entry, words, ?_, last.cursor, final⟩
  apply tagged_flat_iff.mpr
  intro i j
  exact (words i j).trans (tag_eq (X i j)).symm

theorem parity_run (l : Layout W b xp u n) (d : Entry b xp X s)
    (fit : FitsTable w X) (wide : width u n w ≤ (W.env 0).width) :
    Runs W parityText s (ticks u n) (writes xp u n) (Result b xp X s) ∧
      PrefixIn parityText s (ticks u n) (writes xp u n) := by
  obtain ⟨_, path, post⟩ := parity_exact l d fit wide
  exact ⟨path.runs post, path.writes⟩

#print axioms frame_of
#print axioms Entry.keep
#print axioms Filling.step
#print axioms tagged_flat_iff
#print axioms parity_exact
#print axioms parity_run

end CVPRelease.ParityRows
