import ExactCVP.ReleaseCacheRAMClose

/-! # Physical row contents and preservation across later iterations -/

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

structure RowAtCache (a : ℕ) (X : Data m n) (y : Column m) (S : Table m n)
    (i : Fin n) (s : Memory) : Prop where
  entries : ∀ j, s (a+i.val*n+j.val) = dot (S.cols i) (X j)
  target : s (targets a n+i.val) = dot (S.cols i) y
  diag : s (diagonals a n+i.val) = dot (S.cols i) (X i)
  prev : s (predecessors a n+i.val) = GramInteger.scale X S i.val i.isLt.le

/-- Stores for precisely one row and the registers clobbered during its construction. -/
def rowWrites (a n i : ℕ) :=
  lineWrites (a+i*n) n ∪ closeWrites a n i ∪ bumpWrites

theorem mem_row {x l : ℕ} : x ∈ rowWrites a n l ↔
    (x = 220 ∨ (20 ≤ x ∧ x < 25) ∨ x = 256 ∨ x = 211 ∨ x = 212 ∨
      x = 31 ∨ x = 33 ∨ x = 34 ∨ x = 35 ∨ x = 36 ∨ x = 38 ∨ x = 39 ∨ x = 40) ∨
    (a+l*n ≤ x ∧ x < a+l*n+n) ∨ x = targets a n+l ∨
    x = diagonals a n+l ∨ x = predecessors a n+l := by
  simp only [rowWrites, Finset.mem_union, mem_line, closeWrites, bumpWrites, Finset.mem_insert,
    Finset.mem_singleton]
  tauto

theorem row_sub (a : ℕ) (i : Fin n) : rowWrites a n i.val ⊆ writes a n := by
  intro x hx
  rw [mem_row] at hx
  rw [writes,Finset.mem_union,mem_bank,mem_rg]
  have := Edge.row_end i n
  unfold predecessors diagonals targets at hx
  unfold cells
  omega

theorem row_low (ha : 257 < a) (i : Fin n) (fr : SameOutside (rowWrites a n i.val) s u)
    {x : ℕ} (hx : x = 30 ∨ x = 32 ∨ x = denominator a n) : u x = s x := by
  apply fr
  rw [mem_row]
  have := Edge.row_end i n
  unfold denominator predecessors diagonals targets at *
  omega

theorem RowAtCache.keep {l i : Fin n} (h : RowAtCache a X y S l s) (ha : 257 < a)
    (lt : l.val < i.val) (fr : SameOutside (rowWrites a n i.val) s u) :
    RowAtCache a X y S l u := by
  have := Edge.row_end i n
  refine ⟨fun j => (fr _ ?_).trans (h.entries j),(fr _ ?_).trans h.target,
    (fr _ ?_).trans h.diag,(fr _ ?_).trans h.prev⟩
  · have := GramRAM.col_before lt j
    rw [mem_row]
    unfold predecessors diagonals targets
    omega
  all_goals
    rw [mem_row]
    unfold predecessors diagonals targets
    omega

theorem Pointers.keep {l : ℕ} (h : Pointers p a m n l k s)
    (fr : ∀ x : ℕ, x = 211 ∨ x = 31 ∨ x = 34 ∨ x = 35 ∨ x = 36 ∨ x = 39 →
      u x = s x) : Pointers p a m n l k u :=
  ⟨(fr 211 (by decide)).trans h.pivot,(fr 31 (by decide)).trans h.count,
    (fr 34 (by decide)).trans h.target,(fr 35 (by decide)).trans h.diag,
    (fr 36 (by decide)).trans h.prev,(fr 39 (by decide)).trans h.load⟩

theorem Size.scale (size : Size W w D X y S) (lay : Layout W p q a m n) {l : ℕ}
    (hl : l ≤ n) : bits (GramInteger.scale X S l hl) ≤ (W.env 0).width := by
  cases l with
  | zero =>
    have := lay.room
    exact address_word (i := 1) (by omega)
  | succ j =>
    exact (dot_bits (size.vs ⟨j,hl⟩) (size.xs.1 ⟨j,hl⟩)).trans (dot_fits lay.dim size.wide)

theorem row_exact (lay : Layout W p q a m n) (h : Sources p q X y S s)
    (size : Size W w D X y S) (i : Fin n) (hk : k < n)
    (ptr : Pointers p a m n i.val (k+1) s) (dst : s 33 = ((a+i.val*n : ℕ) : ℤ))
    (old : s 38 = GramInteger.scale X S i.val i.isLt.le) :
    ∃ u, ExactRun W rowText s u (rowTicks m n) (rowWrites a n i.val) ∧
      RowAtCache a X y S i u ∧ Pointers p a m n (i.val+1) k u ∧
      u 33 = ((a+(i.val+1)*n : ℕ) : ℤ) ∧
      u 38 = GramInteger.scale X S (i.val+1) i.isLt := by
  obtain ⟨v,line,done⟩ := line_exact lay h size i ptr.pivot dst
  have low := lay.low
  have top := lay.top
  have lt := Edge.flat_bound i i
  unfold cells at top
  have before : Pointers p a m n i.val (k+1) v :=
    ptr.keep fun x _ => line.frame _ (by rw [mem_line]; omega)
  have ww := dot_fits lay.dim size.wide
  obtain ⟨z,close,t,e,d,new⟩ := close_exact
    (r := a+i.val*n+i.val) (b := targets a n+i.val) (c := diagonals a n+i.val)
    (d := predecessors a n+i.val) (by omega) (by unfold targets; omega)
    (by unfold diagonals; omega) (by unfold predecessors; omega)
    (by unfold predecessors diagonals targets; omega)
    before.target before.diag before.prev before.load done.target
    ((line.frame 38 (by rw [mem_line]; omega)).trans old) (done.entries i)
    ((dot_bits (size.vs i) size.xs.2).trans ww) (size.scale lay i.isLt.le)
    ((dot_bits (size.vs i) (size.xs.1 i)).trans ww)
  have clos : ExactRun W (block closeOps) v z 4 (closeWrites a n i.val) := close
  have held : ∀ x : ℕ, x ≤ 211 → x ≠ 38 → z x = v x := by
    intro x _ _
    apply clos.frame
    simp only [closeWrites,Finset.mem_insert,Finset.mem_singleton,predecessors,diagonals,targets]
    omega
  have after : Pointers p a m n i.val (k+1) z :=
    before.keep fun x _ => held _ (by omega) (by omega)
  have keep : ∀ r : ℕ, r = 30 ∨ r = 210 ∨ r = 216 → z r = s r := by
    intro r _
    refine (clos.frame _ ?_).trans (line.frame _ ?_)
    · simp only [closeWrites,Finset.mem_insert,Finset.mem_singleton,predecessors,diagonals,targets]
      omega
    · rw [mem_line]
      omega
  obtain ⟨u,bump,final⟩ := bump_exact lay i hk ((keep _ (by decide)).trans h.dim)
    ((keep _ (by decide)).trans h.count) ((keep _ (by decide)).trans h.one) after
  have hi : ∀ r : ℕ, 257 < r → u r = z r := by
    intro r _
    apply bump.frame
    simp only [bumpWrites,Finset.mem_insert,Finset.mem_singleton]
    omega
  have sub₁ : lineWrites (a+i.val*n) n ⊆ rowWrites a n i.val :=
    Finset.subset_union_left.trans Finset.subset_union_left
  have sub₂ : closeWrites a n i.val ⊆ rowWrites a n i.val :=
    Finset.subset_union_right.trans Finset.subset_union_left
  have sub₃ : bumpWrites ⊆ rowWrites a n i.val := Finset.subset_union_right
  refine ⟨u,(line.enlarge sub₁).seq ((clos.enlarge sub₂).seq (bump.enlarge sub₃)),
    ⟨?_,(hi _ (by unfold targets; omega)).trans t,
      (hi _ (by unfold diagonals targets; omega)).trans e,
      (hi _ (by unfold predecessors diagonals targets; omega)).trans d⟩,final,
    (bump.frame 33 (by decide)).trans ((held 33 (by decide) (by decide)).trans done.cursor),
    (bump.frame 38 (by decide)).trans new⟩
  intro j
  have := Edge.flat_bound i j
  refine (hi _ (by omega)).trans ((clos.frame _ ?_).trans (done.entries j))
  simp only [closeWrites,Finset.mem_insert,Finset.mem_singleton,predecessors,diagonals,targets]
  omega

#print axioms row_exact
end CVPRelease.CacheRAM
