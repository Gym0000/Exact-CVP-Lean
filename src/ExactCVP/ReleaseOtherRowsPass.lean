import ExactCVP.ReleaseOtherRowsColumn

/-! # The reusable coordinate loop, including the in-place case -/

namespace CVPRelease.OtherRows

open LinftySVP.Algorithm (Memory addressBits bits bits_add_bound bits_sub_bound State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (RowAt TableAt Fits FitsTable ExactRun)
open Split (IntTable)
open LabelMaterial (slot_mem)

namespace Pass

open Edge (Observed Log loopLog loopLog_length)

variable {W : Window} {s : Memory} {w d x y q k : ℕ} {p : Pass} {a b : Fin d → ℤ}

def schedule (p : Pass) (x y q : ℕ) (a b : Fin d → ℤ) : Log :=
  [none] ++ loopLog (p.columnLog x y q a b) d le_rfl

theorem schedule_length (p : Pass) (x y q : ℕ) (a b : Fin d → ℤ) :
    (p.schedule x y q a b).length = ticks d := by
  rw [schedule, List.length_append, loopLog_length (ticks := 9) (fun _ => rfl)]
  rfl

structure Progress (p : Pass) (x y q : ℕ) (a b : Fin d → ℤ) (k : ℕ) (s : Memory) : Prop where
  ptr : Pointers p x y q s
  count : s 238 = (k : ℤ)
  before : ∀ i : Fin d, i.val < k → s (x+i.val) = a i
  right : RowAt s y b
  after : ∀ i : Fin d, k ≤ i.val → s (q+i.val) = p.value (a i) (b i)

theorem Progress.stable (u : Progress p x y q a b k s) (l : Layout W x y q d) :
    Progress p x y q a b k (s.update ctl 1) := by
  have fr := (SameOutside.refl ({256} : Finset ℕ) s).update (a := ctl) (by decide) 1
  have eq (i : ℕ) (hi : 256 < i) := fr i (by simp; omega)
  exact ⟨u.ptr.keep (fun i hi => fr i (by simp; omega)), (fr _ (by decide)).trans u.count,
    fun i hi => (eq _ (l.left.slot i).1).trans (u.before i hi),
    fun i => (eq _ (l.right.slot i).1).trans (u.right i),
    fun i hi => (eq _ (l.dest.slot i).1).trans (u.after i hi)⟩

theorem Progress.step (j : Fin d) (u : Progress p x y q a b (j.val+1) s)
    (l : Layout W x y q d) (ha : Fits w a) (hb : Fits w b) (wide : w+2 ≤ (W.env 0).width) :
    ∃ z, ExactRun W p.column s z 9 (writes q d) ∧ Progress p x y q a b j.val z := by
  obtain ⟨z, path, cnt, out, _⟩ := column_exact j l u.ptr u.count (u.before j (Nat.lt_succ_self _))
    (u.right j) (ha j) (hb j) wide
  have lo := (l.dest.slot j).1
  have low (i : ℕ) (hi : i < 235) := path.frame i (by
    simp only [temps, Finset.mem_insert, Finset.mem_singleton]
    omega)
  have high (i : ℕ) (hi : 256 < i) (ne : i ≠ q+j.val) :=
    path.frame i (by simp only [Finset.mem_insert, ne, not_temp hi, or_self, not_false_eq_true])
  refine ⟨z, path.enlarge (Finset.insert_subset (Finset.mem_union_right _ (slot_mem q j))
    Finset.subset_union_left), u.ptr.keep low, cnt, ?_, ?_, ?_⟩
  · exact fun i hi => (high _ (l.left.slot i).1 (l.unread i j hi)).trans (u.before i (by omega))
  · intro i
    have ne : y+i.val ≠ q+j.val := fun e => Finset.disjoint_left.mp l.free
      (slot_mem y i) (e.symm ▸ slot_mem q j)
    exact (high _ (l.right.slot i).1 ne).trans (u.right i)
  · intro i hi
    rcases eq_or_lt_of_le hi with eq | lt
    · rw [← show j = i from Fin.ext eq]
      exact out
    exact (high _ (l.dest.slot i).1 (by omega)).trans (u.after i lt)

/-- The result depends only on the two signed rows, dimension and pointers.
The store does not read its old contents. -/
theorem exact_run (p : Pass) (l : Layout W x y q d) (r : Pointers p x y q s)
    (dim : s p.dim.val = (d : ℤ)) (xs : RowAt s x a) (ys : RowAt s y b)
    (ha : Fits w a) (hb : Fits w b) (wide : w+2 ≤ (W.env 0).width) :
    ∃ z, ExactRun W p.text s z (ticks d) (writes q d) ∧
      RowAt z q (fun i => p.value (a i) (b i)) ∧ Observed p.text s (p.schedule x y q a b) := by
  obtain ⟨t, start, cnt⟩ := p.start_exact l.dest.room l.dest.len r.one dim
  have high (i : ℕ) (hi : 256 < i) := start.frame i (by simp; omega)
  have base : Progress p x y q a b d t :=
    ⟨r.keep (fun i hi => start.frame i (by simp; omega)), cnt,
      fun i _ => (high _ (l.left.slot i).1).trans (xs i),
      fun i => (high _ (l.right.slot i).1).trans (ys i), fun i hi => by omega⟩
  obtain ⟨z, loop, done, _⟩ := ExactRun.countdown (r := 238) (I := Progress p x y q a b)
    l.dest.room (Finset.mem_union_left _ (by decide : ctl ∈ temps)) l.dest.len
    (fun _ _ h => h.count) (fun _ _ h => h.stable l)
    (fun j _ hj h => h.step ⟨j,hj⟩ l ha hb wide) base
  have initLog : Observed (block p.start) s [none] :=
    Observed.ops _ (by simp [Pass.start, Named.Op.lower]) rfl
  refine ⟨z, (start.enlarge (Finset.singleton_subset_iff.mpr
    (Finset.mem_union_left _ (by decide : 238 ∈ temps)))).seq loop, fun i => done.after i (Nat.zero_le _),
    initLog.seq start rfl (Observed.countdown (reg := 238) (I := Progress p x y q a b)
      (f := p.columnLog x y q a b) (ticks := 9) (fun _ => rfl)
      (fun _ _ h => h.count) (fun _ _ h => h.stable l)
      (fun j _ hj h => h.step ⟨j,hj⟩ l ha hb wide) ?_ base)⟩
  intro j _ u
  obtain ⟨_, _, _, _, obs⟩ := column_exact j l u.ptr u.count (u.before j (Nat.lt_succ_self _))
    (u.right j) (ha j) (hb j) wide
  exact obs

#print axioms text
#print axioms exact_run

end Pass
end CVPRelease.OtherRows
