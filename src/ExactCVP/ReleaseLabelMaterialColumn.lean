import ExactCVP.ReleaseLabelMaterialArithmetic

namespace CVPRelease.LabelMaterial

open LinftySVP.Algorithm (Memory addressBits bits bits_add_bound bits_sub_bound State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (RowAt TableAt Fits FitsTable ExactRun)
open Split (IntTable)

variable {W : Window} {s z : Memory} {x y h p q n w : ℕ} {a b c : Fin n → ℤ}

/-- Two disjoint arrays with the same length. -/
structure Duo (W : Window) (p q n : ℕ) : Prop where
  left : Buffer W p n
  right : Buffer W q n
  sep : Disjoint (rg p n) (rg q n)

def both (p q n : ℕ) := rg p n ∪ rg q n

theorem Duo.row {r : ℕ} (d : Duo W p q (r*n)) (i : Fin r) :
    Duo W (p+i.val*n) (q+i.val*n) n :=
  ⟨d.left.row i, d.right.row i, d.sep.mono (row_sub p n i) (row_sub q n i)⟩

theorem Duo.ne (d : Duo W p q n) (j l : Fin n) : p+j.val ≠ q+l.val :=
  fun e => Finset.disjoint_left.mp d.sep (slot_mem p j) (e.symm ▸ slot_mem q l)

theorem Duo.above {k : ℕ} (d : Duo W p q n) (hk : k ∈ both p q n) : 256 < k :=
  (Finset.mem_union.mp hk).elim d.left.above d.right.above

theorem Duo.slices {r : ℕ} (d : Duo W p q (r*n)) {i j : Fin r} (ne : i ≠ j) :
    Disjoint (both (p+i.val*n) (q+i.val*n) n) (both (p+j.val*n) (q+j.val*n) n) := by
  unfold both
  rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
  exact ⟨⟨row_disj p n ne, d.sep.mono (row_sub p n i) (row_sub q n j)⟩,
    d.sep.symm.mono (row_sub q n i) (row_sub p n j), row_disj q n ne⟩

theorem both_sub {r : ℕ} (p q n : ℕ) (i : Fin r) :
    both (p+i.val*n) (q+i.val*n) n ⊆ both p q (r*n) :=
  Finset.union_subset_union (row_sub p n i) (row_sub q n i)

def column : Text :=
  .seq (block down) (.seq (block (fetch ⟨240, by decide⟩ ⟨234, by decide⟩ ⟨238, by decide⟩))
    (.seq (block (fetch ⟨241, by decide⟩ ⟨235, by decide⟩ ⟨238, by decide⟩))
    (.seq (block (fetch ⟨242, by decide⟩ ⟨223, by decide⟩ ⟨238, by decide⟩))
      (.seq (block combine)
      (.seq (block (put ⟨244, by decide⟩ ⟨236, by decide⟩ ⟨238, by decide⟩))
            (block (put ⟨243, by decide⟩ ⟨237, by decide⟩ ⟨238, by decide⟩)))))))

def rowText : Text := .seq (block (init ⟨211, by decide⟩)) (.whilePos ⟨238, by decide⟩ column)
def rowTicks (n : ℕ) := 2 + (n*(18+3)+3)
def columnWrites (l r : ℕ) : Finset ℕ := insert l (insert r inner)
def rowWrites (p q n : ℕ) := inner ∪ both p q n

theorem col_sub (p q : ℕ) (j : Fin n) :
    columnWrites (p+j.val) (q+j.val) ⊆ rowWrites p q n :=
  Finset.insert_subset (Finset.mem_union_right _ (Finset.mem_union_left _ (slot_mem p j)))
    (Finset.insert_subset (Finset.mem_union_right _ (Finset.mem_union_right _ (slot_mem q j)))
      Finset.subset_union_left)

structure RowLayout (W : Window) (x y h p q n : ℕ) : Prop where
  xs : Buffer W x n
  ys : Buffer W y n
  hs : Buffer W h n
  dest : Duo W p q n
  xfree : Disjoint (rg x n) (both p q n)
  yfree : Disjoint (rg y n) (both p q n)
  hfree : Disjoint (rg h n) (both p q n)

structure Ready (x y h p q : ℕ) (a b c : Fin n → ℤ) (s : Memory) : Prop where
  one : s 231 = 1
  left : s 234 = (x : ℤ)
  right : s 235 = (y : ℤ)
  shift : s 223 = (h : ℤ)
  sum : s 236 = (p : ℤ)
  diff : s 237 = (q : ℤ)
  xs : RowAt s x a
  ys : RowAt s y b
  hs : RowAt s h c

theorem Ready.keep (d : Ready x y h p q a b c s) (l : RowLayout W x y h p q n)
    (fr : SameOutside (rowWrites p q n) s z) : Ready x y h p q a b c z := by
  have fix (i : ℕ) (hi : i < 238) : z i = s i := by
    apply fr
    intro e
    rcases Finset.mem_union.mp e with e | e
    · rw [mem_inner] at e
      omega
    · have := l.dest.above e
      omega
  have sep {v : ℕ} (buf : Buffer W v n) (free : Disjoint (rg v n) (both p q n)) :
      Disjoint (rg v n) (rowWrites p q n) := by
    refine Finset.disjoint_union_right.mpr ⟨Finset.disjoint_left.mpr ?_, free⟩
    intro i hi he
    have := buf.above hi
    rw [mem_inner] at he
    omega
  exact ⟨(fix 231 (by decide)).trans d.one, (fix 234 (by decide)).trans d.left,
    (fix 235 (by decide)).trans d.right, (fix 223 (by decide)).trans d.shift,
    (fix 236 (by decide)).trans d.sum, (fix 237 (by decide)).trans d.diff,
    keepRow d.xs (sep l.xs l.xfree) fr, keepRow d.ys (sep l.ys l.yfree) fr,
    keepRow d.hs (sep l.hs l.hfree) fr⟩

theorem column_exact (j : Fin n) (l : RowLayout W x y h p q n)
    (d : Ready x y h p q a b c s) (cnt : s 238 = ((j.val+1 : ℕ) : ℤ))
    (key : s 239 = pack (fun i => a i-b i) (j.val+1))
    (ha : Fits w a) (hb : Fits w b) (hc : Fits w c)
    (wide : w+2 ≤ (W.env 0).width) (wn : n ≤ (W.env 0).width) :
    ∃ z, ExactRun W column s z 18 (columnWrites (p+j.val) (q+j.val)) ∧
      z 238 = (j.val : ℤ) ∧ z 239 = pack (fun i => a i-b i) j.val ∧
      z (p+j.val) = a j+b j+c j ∧ z (q+j.val) = a j-b j := by
  have room := l.xs.room
  have step := j.isLt.trans_le l.xs.len
  have basic : w ≤ (W.env 0).width := by omega
  obtain ⟨u, dec, curr⟩ := down_exact room step d.one cnt
  have du := d.keep l (dec.frame.mono (Finset.singleton_subset_iff.mpr
    (Finset.mem_union_left _ (by decide))))
  obtain ⟨v, readA, av⟩ := fetch_exact 240 234 238 du.left curr (l.xs.slot j).1
    (l.xs.slot j).2 (du.xs j) ((ha j).trans basic)
  have dv := du.keep l (readA.frame.mono (Finset.singleton_subset_iff.mpr
    (Finset.mem_union_left _ (by decide))))
  have cv := (readA.frame 238 (by decide)).trans curr
  obtain ⟨t, readB, bv⟩ := fetch_exact 241 235 238 dv.right cv (l.ys.slot j).1
    (l.ys.slot j).2 (dv.ys j) ((hb j).trans basic)
  have dt := dv.keep l (readB.frame.mono (Finset.singleton_subset_iff.mpr
    (Finset.mem_union_left _ (by decide))))
  have ct := (readB.frame 238 (by decide)).trans cv
  obtain ⟨f, readC, hv⟩ := fetch_exact 242 223 238 dt.shift ct (l.hs.slot j).1
    (l.hs.slot j).2 (dt.hs j) ((hc j).trans basic)
  have pre := (dec.enlarge (show {238} ⊆ rg 238 5 by decide)).seq
    ((readA.enlarge (by decide)).seq ((readB.enlarge (by decide)).seq (readC.enlarge (by decide))))
  have acc : f 239 = pack (fun i => a i-b i) (j.val+1) :=
    (readC.frame _ (by decide)).trans ((readB.frame _ (by decide)).trans
      ((readA.frame _ (by decide)).trans ((dec.frame _ (by decide)).trans key)))
  obtain ⟨g, calcRun, diff, sum, key'⟩ := combine_exact room wide
    ((readC.frame 240 (by decide)).trans ((readB.frame 240 (by decide)).trans av))
    ((readC.frame 241 (by decide)).trans bv) hv acc (ha j) (hb j) (hc j)
    (by have := pack_bits (fun i => a i-b i) (j.val+1); omega)
  have cg := (calcRun.frame 238 (by decide)).trans ((readC.frame 238 (by decide)).trans ct)
  have pg := (calcRun.frame 236 (by decide)).trans ((pre.frame 236 (by decide)).trans d.sum)
  have qg := (calcRun.frame 237 (by decide)).trans ((pre.frame 237 (by decide)).trans d.diff)
  obtain ⟨lp,hp⟩ := l.dest.left.slot j
  obtain ⟨lq,hq⟩ := l.dest.right.slot j
  obtain ⟨e, putA, valA⟩ := put_exact 244 236 238 (by decide) pg cg lp hp sum
    ((sum_bits (ha j) (hb j) (hc j)).trans wide)
  have same (i : ℕ) (hi : i < 246) : e i = g i :=
    putA.frame i (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
  obtain ⟨z, putB, valB⟩ := put_exact 243 237 238 (by decide)
    ((same 237 (by decide)).trans qg) ((same 238 (by decide)).trans cg) lq hq
    ((same 243 (by decide)).trans diff)
    ((bits_sub_bound _ _ (ha j) (hb j)).trans (by omega))
  have endEq (i : ℕ) (hi : i < 246) : z i = g i :=
    (putB.frame i (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)).trans (same i hi)
  have ne := l.dest.ne j j
  refine ⟨z, ?_, (endEq 238 (by decide)).trans cg, ?_, ?_, valB⟩
  · refine (dec.enlarge ?_).seq ((readA.enlarge ?_).seq ((readB.enlarge ?_).seq
      ((readC.enlarge ?_).seq ((calcRun.enlarge ?_).seq ((putA.enlarge ?_).seq
      (putB.enlarge ?_)))))) <;>
      simp [columnWrites, Finset.insert_subset_iff, mem_inner]
  · rw [endEq 239 (by decide), pack_step _ j]
    exact key'
  · exact (putB.frame _ (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)).trans valA

#print axioms column
#print axioms column_exact

end CVPRelease.LabelMaterial
