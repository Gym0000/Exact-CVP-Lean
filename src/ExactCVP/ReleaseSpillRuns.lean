import ExactCVP.ReleaseSpillPiece

/-!
# Ordered transfers and library contracts

The head of a list cannot change a later source. Conversely the tail
cannot overwrite the head destination. The second fact uses distinctness
when restoring and strict separation of successive cells when saving.
-/

namespace CVPRelease.Spill

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

variable {W : Window} {d : Direction} {h r : Reg} {rs : List Reg} {p a k i : ℕ}
  {m u v : Memory}

theorem Valid.pointer (ok : Valid h rs) (high : 258 ≤ p) :
    h.val ∉ writes d h p rs := by
  cases d with
  | save => rw [mem_save]; have := ptr_ne h; omega
  | restore =>
    rw [mem_restore]
    rintro (bad | ⟨b, hb, bad⟩)
    · exact ptr_ne h bad
    · exact (ok.2 b hb).1 bad

theorem Valid.head_free (ok : Valid h (r :: rs)) (high : 258 ≤ a) :
    dst d r a ∉ writes d h (a+1) rs := by
  cases d with
  | save => rw [mem_save, dst]; omega
  | restore =>
    rw [mem_restore, dst]
    rintro (bad | ⟨b, hb, eq⟩)
    · exact ok.ne List.mem_cons_self bad
    · exact (List.nodup_cons.mp ok.1).1 (Fin.ext eq ▸ hb)

theorem Valid.next_ptr (ok : Valid h (r :: rs)) (high : 258 ≤ a)
    (fr : SameOutside {(scratch h).val, dst d r a} m u) : u h.val = m h.val := by
  apply fr
  have diff := (ok.2 r List.mem_cons_self).1
  have := ptr_ne h
  cases d <;> simp only [Finset.mem_insert, Finset.mem_singleton, dst] <;> omega

theorem Valid.tail_read (ok : Valid h (r :: rs)) (high : 258 ≤ a)
    (fr : SameOutside {(scratch h).val, dst d r a} m u) (hi : i < rs.length) :
    u (src d rs[i] (a+1+i)) = m (src d rs[i] (a+(i+1))) := by
  rw [show a+(i+1) = a+1+i by omega]
  apply fr
  have ne := ok.tail.ne (List.getElem_mem hi)
  cases d <;> simp only [Finset.mem_insert, Finset.mem_singleton, src, dst] <;> omega

/-- Induction with an arbitrary starting offset. The bound is exclusive,
so the final transfer may access the very last word of the window. -/
theorem checked_from (ok : Valid h rs) (high : 258 ≤ p) (ptr : m h.val = (p : ℤ))
    (room : p+k+rs.length ≤ W.hi) (wide : Fits d (p+k) rs m W.width) :
    ∃ u, Checked W (ops d h k rs) m u (writes d h (p+k) rs) ∧
      Ordered d (p+k) rs m u := by
  induction rs generalizing k m with
  | nil =>
    exact ⟨m, ⟨by trivial, by trivial, rfl⟩, fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | cons r rs ih =>
    rw [List.length_cons] at room
    have lo : 258 ≤ p+k := by omega
    have fit : bits (m (src d r (p+k))) ≤ W.width := wide 0 (by simp)
    obtain ⟨y, head, first, _⟩ := piece_checked high (by omega : p+k < W.hi) ptr
      (ok.ne List.mem_cons_self) fit
    have here := (ok.next_ptr lo head.frame).trans ptr
    have rest : Fits d (p+(k+1)) rs y W.width := by
      intro i hi
      rw [← Nat.add_assoc p k 1, ok.tail_read lo head.frame hi]
      exact wide (i+1) (Nat.succ_lt_succ hi)
    obtain ⟨v, tail, next⟩ := ih ok.tail here (k := k+1) (by omega) rest
    have sub : {(scratch h).val, dst d r (p+k)} ⊆ writes d h (p+k) (r :: rs) := by
      rw [writes_cons]
      exact Finset.insert_subset (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
        (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self ..))
    have more : writes d h (p+(k+1)) rs ⊆ writes d h (p+k) (r :: rs) := by
      rw [writes_cons]
      exact Finset.subset_insert ..
    refine ⟨v, (head.enlarge sub).append (tail.enlarge more), ?_⟩
    intro i hi
    cases i with
    | zero => exact (tail.frame _ (ok.head_free lo)).trans first
    | succ i =>
      have lt : i < rs.length := Nat.lt_of_succ_lt_succ hi
      have eq := (next i lt).trans (ok.tail_read lo head.frame lt)
      rw [List.getElem_cons_succ, show p+k+i.succ = p+(k+1)+i by omega]
      rw [show p+k+(i+1) = p+(k+1)+i by omega] at eq
      exact eq

/-- The certificate retains the actual block evaluation and exact fuel. -/
theorem checked (ok : Valid h rs) (high : 258 ≤ p) (ptr : m h.val = (p : ℤ))
    (room : p+rs.length ≤ W.hi) (wide : Fits d p rs m W.width) :
    ∃ u, Checked W (ops d h 0 rs) m u (writes d h p rs) ∧ Ordered d p rs m u :=
  checked_from (k := 0) ok high ptr room wide

theorem exact_run (ok : Valid h rs) (high : 258 ≤ p) (ptr : m h.val = (p : ℤ))
    (room : p+rs.length ≤ W.hi) (wide : Fits d p rs m W.width) :
    ∃ u, Edge.ExactRun W (text d h rs) m u (3*rs.length) (writes d h p rs) ∧
      Ordered d p rs m u ∧ u h.val = (p : ℤ) := by
  obtain ⟨u, c, result⟩ := checked ok high ptr room wide
  have path := c.exactRun
  rw [ops_length] at path
  exact ⟨u, path, result, (path.frame _ (ok.pointer high)).trans ptr⟩

theorem save_runs (ok : Valid h rs) (high : 258 ≤ p) (ptr : m h.val = (p : ℤ))
    (room : p+rs.length ≤ W.hi) (wide : ∀ r ∈ rs, bits (m r.val) ≤ W.width) :
    Runs W (saveText rs h) m (3*rs.length) (writes .save h p rs)
      (fun u => (∀ i (hi : i < rs.length), u (p+i) = m rs[i].val) ∧ u h.val = (p : ℤ)) := by
  have fits : Fits .save p rs m W.width := fun _ hi => wide _ (List.getElem_mem hi)
  obtain ⟨_, path, result, same⟩ := exact_run ok high ptr room fits
  exact path.runs ⟨result, same⟩

theorem restore_runs (ok : Valid h rs) (high : 258 ≤ p) (ptr : m h.val = (p : ℤ))
    (room : p+rs.length ≤ W.hi) (wide : ∀ i < rs.length, bits (m (p+i)) ≤ W.width) :
    Runs W (restoreText rs h) m (3*rs.length) (writes .restore h p rs)
      (fun u => (∀ i (hi : i < rs.length), u rs[i].val = m (p+i)) ∧ u h.val = (p : ℤ)) := by
  obtain ⟨_, path, result, same⟩ := exact_run (d := .restore) ok high ptr room wide
  exact path.runs ⟨result, same⟩

theorem prefixIn (ok : Valid h rs) (high : 258 ≤ p) (ptr : m h.val = (p : ℤ))
    (room : p+rs.length ≤ W.hi) (wide : Fits d p rs m W.width) :
    PrefixIn (text d h rs) m (3*rs.length) (writes d h p rs) := by
  obtain ⟨_, path, _⟩ := exact_run ok high ptr room wide
  exact path.writes

#print axioms checked_from
#print axioms exact_run
#print axioms save_runs
#print axioms restore_runs
#print axioms prefixIn

end CVPRelease.Spill
