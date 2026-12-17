import ExactCVP.ReleaseCacheRAMLine

/-! # The column countdown and target call -/

namespace CVPRelease.CacheRAM

open LinftySVP.Algorithm (bits addressBits Memory State Program)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column Table dot basis)
open GramRAM (Packed Small DotInput DotLayout GramLayout dotText dotTicks dotWrites
  dotWidth dot_bits dot_fits dot_exact mem_dotWrites Placed code)
open Edge (ExactRun RowAt Fits)

variable {W : Window} {s u : Memory} {p q a m n w k : ℕ} {D : ℤ}
  {X : Data m n} {y : Column m} {S : Table m n}

variable {i : Fin n}

theorem Scan.step (h : Scan p q a X y S i (k+1) s) (lay : Layout W p q a m n)
    (size : Size W w D X y S) (hk : k < n) :
    ∃ u, ExactRun W pairText s u (dotTicks m + 4) (lineWrites (a+i.val*n) n) ∧
      Scan p q a X y S i k u := by
  let j : Fin n := ⟨n-(k+1),by omega⟩
  have next : n-k = j.val+1 := by dsimp [j]; omega
  have bounds := lay.pair i j.val j.isLt.le
  have args : DotInput (p+i.val*m) (q+j.val*m) (S.cols i) (X j) s :=
    ⟨h.data.dim,h.pivot,h.src,h.data.ys.col i,h.data.xs.col j⟩
  have wide := dot_fits lay.dim size.wide
  obtain ⟨v,calcDot,val⟩ := dot_exact bounds args (size.vs i) (size.xs.1 j) wide
  have keep : ∀ l : ℕ, 30 ≤ l → l ≤ 40 → v l = s l :=
    fun l _ _ => calcDot.frame _ (by rw [mem_dotWrites]; omega)
  have low := lay.low
  have top := lay.top
  unfold cells at top
  have lt := Edge.flat_bound i j
  have hi : a+i.val*n+j.val < W.hi := by omega
  obtain ⟨u,put,cnt,src,dst,word⟩ := put_exact (b := a+i.val*n+j.val) (by omega) hi
    bounds.qEnd (hk.trans_le lay.count) ((dot_bits (size.vs i) (size.xs.1 j)).trans wide)
    ((keep 30 le_rfl (by decide)).trans h.data.one) ((keep 40 (by decide) le_rfl).trans h.count)
    val.input.dim val.input.original ((keep 33 (by decide) (by decide)).trans h.dst) val.value
  have sub : insert (a+i.val*n+j.val) {33,40,212} ⊆ lineWrites (a+i.val*n) n := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [mem_line]
    omega
  have path := (calcDot.enlarge (Finset.subset_union_left.trans
    (Finset.subset_union_left : lineLocal ⊆ lineWrites (a+i.val*n) n))).seq (put.enlarge sub)
  have frame : SameOutside (lineWrites (a+i.val*n) n) s u := path.frame
  have held : ∀ r : ℕ, r = 30 ∨ r = 32 ∨ r = 211 → u r = s r :=
    fun r _ => frame _ (by rw [mem_line]; omega)
  refine ⟨u,path,h.data.keep lay (frame.mono (line_sub a i)) (held _ (.inl rfl))
    (held _ (.inr (.inl rfl))), (held _ (.inr (.inr rfl))).trans h.pivot,cnt,?_,?_,?_⟩
  · rw [next,Nat.succ_mul,← Nat.add_assoc]
    exact src
  · rw [next,← Nat.add_assoc]
    exact dst
  · intro l hl
    rw [next] at hl
    by_cases eq : l = j
    · subst l
      exact word
    have ne : l.val ≠ j.val := fun e => eq (Fin.ext e)
    refine (put.frame _ ?_).trans ((calcDot.frame _ ?_).trans (h.entries l ?_))
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    · rw [mem_dotWrites]
      omega
    · change l.val < j.val
      omega

structure Line (a : ℕ) (X : Data m n) (y : Column m) (S : Table m n) (i : Fin n)
    (s : Memory) : Prop where
  entries : ∀ j, s (a+i.val*n+j.val) = dot (S.cols i) (X j)
  target : s 220 = dot (S.cols i) y
  cursor : s 33 = ((a+(i.val+1)*n : ℕ) : ℤ)

theorem line_exact (lay : Layout W p q a m n) (h : Sources p q X y S s)
    (size : Size W w D X y S) (i : Fin n)
    (pivot : s 211 = ((p+i.val*m : ℕ) : ℤ)) (dst : s 33 = ((a+i.val*n : ℕ) : ℤ)) :
    ∃ u, ExactRun W lineText s u (lineTicks m n) (lineWrites (a+i.val*n) n) ∧
      Line a X y S i u := by
  obtain ⟨v,start,cnt,src⟩ := reset_exact lay h
  have sub : ({40,212} : Finset ℕ) ⊆ lineWrites (a+i.val*n) n := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rw [mem_line]
    omega
  have init : Scan p q a X y S i n v := by
    refine ⟨h.keep lay (start.frame.mono (sub.trans (line_sub a i)))
      (start.frame 30 (by decide)) (start.frame 32 (by decide)),
      (start.frame 211 (by decide)).trans pivot,cnt,?_,?_,?_⟩
    · simpa using src
    · simpa using (start.frame 33 (by decide)).trans dst
    · intro j hj
      omega
  have ctrl : ctl ∈ lineWrites (a+i.val*n) n := mem_line.mpr (.inl (.inr (.inr rfl)))
  obtain ⟨z,loop,out,_⟩ := ExactRun.countdown (r := r[40]) (b := pairText)
    (ticks := dotTicks m + 4) (I := Scan p q a X y S i) lay.room ctrl lay.count
    (fun _ _ g => g.count) (fun _ _ g => g.control lay)
    (fun _ _ hk g => g.step lay size hk) init
  have args : DotInput (p+i.val*m) (q+n*m) (S.cols i) y z :=
    ⟨out.data.dim,out.pivot,out.src,out.data.ys.col i,out.data.xs.target⟩
  obtain ⟨u,last,val⟩ := dot_exact (lay.pair i n le_rfl) args (size.vs i) size.xs.2
    (dot_fits lay.dim size.wide)
  have low := lay.low
  have incl : dotWrites ⊆ lineWrites (a+i.val*n) n :=
    Finset.subset_union_left.trans Finset.subset_union_left
  refine ⟨u,(start.enlarge sub).seq (loop.seq (last.enlarge incl)),?_,val.value,?_⟩
  · intro j
    exact (last.frame _ (by rw [mem_dotWrites]; omega)).trans (out.entries j j.isLt)
  · rw [Nat.succ_mul,← Nat.add_assoc]
    exact (last.frame 33 (by rw [mem_dotWrites]; omega)).trans out.dst

#print axioms line_exact
end CVPRelease.CacheRAM
