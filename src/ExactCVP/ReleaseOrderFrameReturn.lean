import ExactCVP.ReleaseOrderFrameStack

/-!
# Two physical returns

Both passes first fetch the link, then spill the two actual reply words,
then reload the original bank. The last instruction writes the returned
frontier to 129 on the first pass and to 225 on the second.
-/

namespace CVPRelease.OrderFrame

open LinftySVP.Algorithm (Memory Program State run run_add bits addressBits)
open LinftySVP.Algorithm.Structured (At fragment fragment_length SameOutside Op)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

open Spill (Checked)
open Spec (Coeff)

variable {F p f n w j : ℕ} {m a b s t : Memory} {x : Option (Coeff n)} {q : Pass}

theorem Completed.small (h : Completed p f w a b x) (lo : 265 ≤ f)
    (hj : j = 183 ∨ j = 184) : bits (b j) ≤ addressBits f := by
  suffices ∃ k : ℕ, b j = (k : ℤ) ∧ k ≤ f by
    obtain ⟨k, eq, le⟩ := this
    rw [eq]
    exact Nat.size_le_size le
  cases x with
  | none =>
    obtain ⟨tag, ptr, _⟩ := h.row
    exact ⟨0, by rcases hj with rfl | rfl <;> assumption, Nat.zero_le _⟩
  | some y =>
    obtain ⟨tag, d, ptr, _, le, _⟩ := h.row
    rcases hj with rfl | rfl
    · exact ⟨1, tag, by omega⟩
    · exact ⟨d, ptr, by omega⟩

def publishWrites (q : Pass) (F : ℕ) := {20,222} ∪ rg (F+offset q) 2

theorem mem_publish : j ∈ publishWrites q F ↔
    (j = 20 ∨ j = 222) ∨ F+offset q ≤ j ∧ j < F+offset q+2 := by
  simp only [publishWrites, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_rg]

/-- Equations for both cells hold even on a miss. -/
structure PairAt (d : ℕ) (s t : Memory) : Prop where
  tag : t d = s 183
  ptr : t (d+1) = s 184

theorem publish_checked (q : Pass) (st : Stack F m b) (space : free F ≤ f)
    (h : Completed p f w a b x) :
    ∃ u, Checked (window m f)
        (recoverOps ++ Spill.ops .save baseReg (offset q) fields) b u (publishWrites q F) ∧
      Stack F m u ∧ u 222 = (F : ℤ) ∧ PairAt (F+offset q) b u := by
  have high := st.high
  have bound := offset_le q
  unfold free at space
  obtain ⟨s, recov, ptr⟩ := recover_checked (W := window m f) high
    (show F ≤ f by omega) st.link
  have keep (j : ℕ) (hj : j = 183 ∨ j = 184) : s j = b j :=
    recov.frame _ (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
  have fit : Spill.Fits .save (F+offset q) fields s (window m f).width := by
    intro i hi
    have hj : fields[i].val = 183 ∨ fields[i].val = 184 := by
      rw [fields_length] at hi
      interval_cases i
      · exact .inl rfl
      · exact .inr rfl
    rw [Spill.src, keep _ hj]
    exact (h.small (by omega) hj).trans (Nat.le_add_left ..)
  obtain ⟨u, store, pair⟩ := Spill.checked_from (h := baseReg) (p := F) (k := offset q)
    (W := window m f) fields_valid (by omega) ptr
    (by rw [fields_length]; change F+offset q+2 ≤ f; omega) fit
  have full : Checked (window m f) (recoverOps ++ Spill.ops .save baseReg (offset q) fields)
      b u (publishWrites q F) := by
    refine (recov.enlarge (Finset.subset_union_left)).append (store.enlarge ?_)
    intro i hi
    rw [Spill.mem_save, fields_length, show (Spill.scratch baseReg).val = 20 from rfl] at hi
    change i ∈ publishWrites q F
    rw [mem_publish]; omega
  have next := st.keep (b := u) (full.frame _ (by rw [mem_publish]; omega))
    (fun j hj _ out => full.frame _ (by rw [mem_publish]; omega))
  have base : u 222 = (F : ℤ) :=
    (store.frame 222 (fields_valid.pointer (by omega : 258 ≤ F+offset q))).trans ptr
  exact ⟨u, full, next, base, (pair 0 (by decide)).trans (keep 183 (.inl rfl)),
    (pair 1 (by decide)).trans (keep 184 (.inr rfl))⟩

def loadWrites : Finset ℕ := insert 20 (Spill.registers caller)

theorem mem_load : j ∈ loadWrites ↔ j = 20 ∨ Caller j := by
  rw [loadWrites, Finset.mem_insert, caller_mem]

theorem reload_checked (st : Stack F m s) (space : free F ≤ f) (base : s 222 = (F : ℤ)) :
    ∃ u, Checked (window m f) (Spill.ops .restore baseReg 4 caller) s u loadWrites ∧
      ∀ i, Caller i → u i = m i := by
  have fit : Spill.Fits .restore (F+4) caller s (window m f).width := by
    intro i hi
    rw [Spill.src, st.saved i hi]
    exact caller_bits ..
  obtain ⟨u, load, bank⟩ := Spill.checked_from (h := baseReg) (p := F) (k := 4)
    (W := window m f) caller_valid (by have := st.high; omega) base space fit
  refine ⟨u, load, ?_⟩
  intro i hi
  obtain ⟨r, hr, rfl⟩ := Spill.mem_registers.mp (caller_mem.mpr hi)
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hr
  exact (bank k hk).trans (st.saved k hk)

/-- The return always leaves a valid link and a clean suffix. Only the
designated pair is changed in high memory. -/
structure Published (q : Pass) (F f : ℕ) (m b u : Memory) : Prop extends Stack F m u where
  space : free F ≤ f
  base : u 222 = (F : ℤ)
  port : u (cursor q).val = (f : ℤ)
  bank : ∀ i, Caller i → i ≠ (cursor q).val → u i = m i
  clean : Guest.Clean f u
  pair : PairAt (F+offset q) b u
  outside : ∀ j, 265 ≤ j → j < F+offset q ∨ F+offset q+2 ≤ j → u j = b j

theorem Published.ready (h : Published .first F f m b t) : Ready F f m t :=
  ⟨h.toStack, h.space, h.port, h.bank, h.clean⟩

theorem Published.restored (h : Published .second F f m b t) (i : ℕ) (hi : Caller i) :
    t i = m i := h.bank i hi (by change i ≠ 225; unfold Caller at hi; omega)

theorem return_checked (q : Pass) (r : Ready F p m a) (h : Completed p f w a b x) :
    ∃ u, Checked (window m f) (returnOps q) b u (returnWrites q F) ∧ Published q F f m b u := by
  have high := r.high
  have space := r.room.trans h.growth
  have enough : F+17 ≤ f := space
  have bound := offset_le q
  obtain ⟨s, pub, st, ptr, pair⟩ := publish_checked q (h.stack r) space h
  obtain ⟨v, load, bank⟩ := reload_checked st space ptr
  have restored (j : ℕ) (hj : j = 173 ∨ j = 222 ∨ 257 ≤ j) : v j = s j :=
    load.frame j (by rw [mem_load, Caller]; omega)
  have port : v 173 = (f : ℤ) := (restored 173 (.inl rfl)).trans
    ((pub.frame _ (by rw [mem_publish]; omega)).trans h.frontier)
  obtain ⟨u, write, final⟩ := forward_checked (f := f) (W := window m f) q (by omega) le_rfl port
  have full : Checked (window m f) (returnOps q) b u (returnWrites q F) := by
    rw [returnOps, ← List.append_assoc]
    refine (pub.enlarge ?_).append ((load.enlarge ?_).append (write.enlarge ?_))
    · intro i hi
      rw [mem_publish] at hi
      rw [mem_return]; omega
    · intro i hi
      rw [mem_load] at hi
      exact mem_return.mpr (.inl (hi.imp_left fun e => .inl e))
    · intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rw [mem_return]; omega
  have apart : (cursor q).val ≠ 222 := by cases q <;> decide
  have same (j : ℕ) (hj : j = 222 ∨ 257 ≤ j) : u j = s j :=
    (write.frame j (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)).trans
      (restored j (.inr hj))
  have next := st.keep (b := u) (same 257 (by omega)) (fun j hj _ _ => same j (by omega))
  have out (j : ℕ) (hj : 265 ≤ j) (away : j < F+offset q ∨ F+offset q+2 ≤ j) : u j = b j :=
    full.frame j (by rw [mem_return, Caller]; omega)
  refine ⟨u, full, next, space, (same _ (.inl rfl)).trans ptr, final, ?_, ?_, ?_, out⟩
  · intro i hi ne
    exact (write.frame _ (by simp only [Finset.mem_insert, Finset.mem_singleton]
                             unfold Caller at hi
                             omega)).trans (bank i hi)
  · intro j hj
    exact (out j (by omega) (.inr (by omega))).trans (h.clean _ hj)
  · exact ⟨(same _ (by omega)).trans pair.tag, (same _ (by omega)).trans pair.ptr⟩

#print axioms Completed.small
#print axioms mem_publish
#print axioms mem_load
#print axioms publish_checked
#print axioms reload_checked
#print axioms Published.ready
#print axioms Published.restored
#print axioms return_checked

end CVPRelease.OrderFrame
