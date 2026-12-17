import ExactCVP.ReleaseLabelMaterialColumn

namespace CVPRelease.LabelMaterial

open LinftySVP.Algorithm (Memory addressBits bits bits_add_bound bits_sub_bound State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (RowAt TableAt Fits FitsTable ExactRun)
open Split (IntTable)

variable {W : Window} {s : Memory} {x y h p q n w : ℕ} {a b c : Fin n → ℤ}

structure Suffix (x y h p q : ℕ) (a b c : Fin n → ℤ) (k : ℕ) (s : Memory) : Prop where
  ready : Ready x y h p q a b c s
  count : s 238 = (k : ℤ)
  key : s 239 = pack (fun i => a i-b i) k
  sum : ∀ i : Fin n, k ≤ i.val → s (p+i.val) = a i+b i+c i
  diff : ∀ i : Fin n, k ≤ i.val → s (q+i.val) = a i-b i

theorem Suffix.stable {k : ℕ} (v : Suffix x y h p q a b c k s)
    (l : RowLayout W x y h p q n) : Suffix x y h p q a b c k (s.update ctl 1) := by
  have fr := (SameOutside.refl ({256} : Finset ℕ) s).update (a := ctl) (by decide) 1
  refine ⟨v.ready.keep l (fr.mono (Finset.singleton_subset_iff.mpr
    (Finset.mem_union_left _ (by decide)))), (fr _ (by decide)).trans v.count,
    (fr _ (by decide)).trans v.key, ?_, ?_⟩
  · exact fun i hi => (fr _ (by have := (l.dest.left.slot i).1; simp; omega)).trans (v.sum i hi)
  · exact fun i hi => (fr _ (by have := (l.dest.right.slot i).1; simp; omega)).trans (v.diff i hi)

theorem suffix_step (j : Fin n) (l : RowLayout W x y h p q n)
    (v : Suffix x y h p q a b c (j.val+1) s)
    (ha : Fits w a) (hb : Fits w b) (hc : Fits w c)
    (wide : w+2 ≤ (W.env 0).width) (wn : n ≤ (W.env 0).width) :
    ∃ z, ExactRun W column s z 18 (rowWrites p q n) ∧ Suffix x y h p q a b c j.val z := by
  obtain ⟨z, path, count, key, sum, diff⟩ := column_exact j l v.ready v.count v.key ha hb hc wide wn
  have full := path.enlarge (col_sub p q j)
  refine ⟨z, full, v.ready.keep l full.frame, count, key, ?_, ?_⟩
  · intro i hi
    rcases eq_or_lt_of_le hi with eq | lt
    · rw [← show j = i from Fin.ext eq]
      exact sum
    have := (l.dest.left.slot i).1
    have := l.dest.ne i j
    exact (path.frame _ (by
      simp only [columnWrites, Finset.mem_insert, mem_inner]
      omega)).trans (v.sum i lt)
  · intro i hi
    rcases eq_or_lt_of_le hi with eq | lt
    · rw [← show j = i from Fin.ext eq]
      exact diff
    have := (l.dest.right.slot i).1
    have := l.dest.ne j i
    exact (path.frame _ (by
      simp only [columnWrites, Finset.mem_insert, mem_inner]
      omega)).trans (v.diff i lt)

theorem row_exact (l : RowLayout W x y h p q n)
    (d : Ready x y h p q a b c s) (dim : s 211 = (n : ℤ))
    (ha : Fits w a) (hb : Fits w b) (hc : Fits w c)
    (wide : w+2 ≤ (W.env 0).width) (wn : n ≤ (W.env 0).width) :
    ∃ z, ExactRun W rowText s z (rowTicks n) (rowWrites p q n) ∧
      RowAt z p (fun i => a i+b i+c i) ∧ RowAt z q (fun i => a i-b i) ∧
      z 239 = pack (fun i => a i-b i) 0 := by
  obtain ⟨t, start, cnt, zero⟩ := init_exact 211 l.xs.room l.xs.len d.one dim
  have first := start.enlarge (show inner ⊆ rowWrites p q n from Finset.subset_union_left)
  have base : Suffix x y h p q a b c n t :=
    ⟨d.keep l first.frame, cnt, zero.trans (pack_end _).symm,
      fun i hi => by omega, fun i hi => by omega⟩
  obtain ⟨z, path, done, _⟩ := ExactRun.countdown (r := 238) (b := column)
    (I := Suffix x y h p q a b c) l.xs.room (Finset.mem_union_left _ (by decide : ctl ∈ inner))
    l.xs.len (fun _ _ v => v.count) (fun _ _ v => v.stable l)
    (fun j _ hj v => suffix_step ⟨j,hj⟩ l v ha hb hc wide wn) base
  exact ⟨z, first.seq path, fun i => done.sum i (Nat.zero_le _),
    fun i => done.diff i (Nat.zero_le _), done.key⟩

#print axioms rowText
#print axioms row_exact

end CVPRelease.LabelMaterial
