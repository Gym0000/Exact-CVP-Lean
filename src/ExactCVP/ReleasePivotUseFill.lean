import ExactCVP.ReleasePivotUseGrid

/-!
# Writing every cell from an arbitrary initial memory
-/

namespace CVPRelease.PivotUse

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Layered.Main.Impl.ReduceBasis.Columns (addr Stored)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
local notation "widthOf" => LinftySVP.Algorithm.bits
local notation "Mem" => LinftySVP.Algorithm.Memory
open Edge (FitsTable TableAt)

open Split (IntTable)

namespace Grid

variable {W : Window} {p m n cost : ℕ} {s u : Mem}
    {rows dst : Fin 256} {A : IntTable m n} {kernel : Text}

/-- A scalar implementation may use the two indices and read any preserved inputs.
It returns a signed word and needs no hypotheses on the old scratch contents. -/
def Computes (W : Window) (p : ℕ) (s : Mem) (A : IntTable m n) (kernel : Text)
    (cost : ℕ) : Prop :=
  ∀ (i : Fin m) (j : Fin n) (u : Mem), SameOutside (area p m n) s u →
    u 76 = i.val → u 78 = j.val → u 79 = 1 →
    Runs W kernel u cost scratch (fun v => v 80 = A i j ∧ widthOf (A i j) ≤ (W.env 0).width)

structure Done (p : ℕ) (s : Mem) (A : IntTable m n) (r c : ℕ) (u : Mem) : Prop where
  frame : SameOutside (area p m n) s u
  one : u 79 = 1
  ptr : u 77 = p
  row : u 76 = r
  cells : ∀ i j, r < i.val ∨ (r = i.val ∧ c ≤ j.val) → u (addr p n i.val j.val) = A i j

def Outer (p : ℕ) (s : Mem) (A : IntTable m n) (r : ℕ) := Done p s A r 0
def Inner (p : ℕ) (s : Mem) (A : IntTable m n) (i : Fin m) (c : ℕ) (u : Mem) :=
  Done p s A i.val c u ∧ u 78 = c

theorem Done.stable {r c : ℕ} (h : Done p s A r c u) (sp : Space W p m n) :
    Done p s A r c (u.update ctl 1) := by
  refine ⟨h.frame.update (by simp [area]) 1, ?_, ?_, ?_, ?_⟩
  · simpa [Finsupp.update_apply,show ctl = 256 from rfl] using h.one
  · simpa [Finsupp.update_apply,show ctl = 256 from rfl] using h.ptr
  · simpa [Finsupp.update_apply,show ctl = 256 from rfl] using h.row
  · intro i j hij
    have := sp.high
    simpa (disch := omega) [Finsupp.update_apply,show ctl = 256 from rfl,addr,ite_eq_right]
      using h.cells i j hij

theorem addr_inj (i r : Fin m) (j c : Fin n)
    (eq : addr p n i.val j.val = addr p n r.val c.val) : i = r ∧ j = c := by
  have e : n*i.val+j.val = n*r.val+c.val := by
    simpa only [addr,Nat.add_assoc,Nat.mul_comm _ n,Nat.add_right_inj] using eq
  have d := congrArg (· / n) e
  have pos : 0 < n := Nat.zero_lt_of_lt j.isLt
  simp only [Nat.mul_add_div pos,Nat.div_eq_of_lt j.isLt,Nat.div_eq_of_lt c.isLt,Nat.add_zero] at d
  rw [d] at e
  exact ⟨Fin.ext d,Fin.ext (Nat.add_left_cancel e)⟩

theorem cell_run (sp : Space W p m n) (hn : s 200 = n)
    (exec : Computes W p s A kernel cost) (i : Fin m) (j : Fin n)
    (h : Inner p s A i (j.val+1) u) :
    Runs W (cell kernel) u (1+(cost+4)) (area p m n) (Inner p s A i j.val) := by
  have high := sp.high
  have sub : {78} ∪ (scratch ∪ {75,addr p n i.val j.val}) ⊆ area p m n := by
    have := Edge.flat_bound i j
    intro x hx
    simp [area,scratch,addr] at hx ⊢
    omega
  refine Runs.mono (E := {78} ∪ (scratch ∪ {75,addr p n i.val j.val}))
    (post := Inner p s A i j.val) ?_ sub le_rfl (fun _ _ h' => h')
  apply (col_run sp j h.2 h.1.one).seq
  intro t ft col
  have keep := h.1.frame.trans (ft.mono (by simp [area]))
  have row := (ft 76 (by decide)).trans h.1.row
  have one := (ft 79 (by decide)).trans h.1.one
  apply (exec i j t keep row col one).seq
  intro v fv result
  have frame := keep.trans (fv.mono (scratch_sub ..))
  have base := (fv 77 (by simp [scratch,show ctl = 256 from rfl])).trans
    ((ft 77 (by decide)).trans h.1.ptr)
  have row' := (fv 76 (by simp [scratch,show ctl = 256 from rfl])).trans row
  have col' := (fv 78 (by simp [scratch,show ctl = 256 from rfl])).trans col
  have one' := (fv 79 (by simp [scratch,show ctl = 256 from rfl])).trans one
  have stride := (frame 200 (outside sp (by decide) (by decide))).trans hn
  apply (send_run sp i j row' col' stride base result.1 result.2).result
  intro y fy out
  have last : {75,addr p n i.val j.val} ⊆ area p m n := by
    exact fun x hx => sub (Finset.mem_union_right _ (Finset.mem_union_right _ hx))
  refine ⟨⟨frame.trans (fy.mono last), (fy 79 (by simp [addr]; omega)).trans one',
    (fy 77 (by simp [addr]; omega)).trans base, (fy 76 (by simp [addr]; omega)).trans row',
    ?_⟩, (fy 78 (by simp [addr]; omega)).trans col'⟩
  intro r c hr
  by_cases e : addr p n r.val c.val = addr p n i.val j.val
  · obtain ⟨rfl,rfl⟩ := addr_inj r i c j e
    exact out
  · have ne : r ≠ i ∨ c ≠ j := by
      by_contra! h'
      exact e (by rw [h'.1,h'.2])
    rw [fy _ (by simp [e]; unfold addr; omega),
      fv _ (by simp [scratch,addr,show ctl = 256 from rfl]; omega),
      ft _ (by simp [addr]; omega)]
    exact h.1.cells _ _ (by omega)

theorem row_step (sp : Space W p m n) (hn : s 200 = n)
    (exec : Computes W p s A kernel cost) (i : Fin m)
    (h : Outer p s A (i.val+1) u) :
    Runs W (row kernel) u (3+(n*(1+(cost+4)+3)+3)) (area p m n)
      (Outer p s A i.val) := by
  have stride := (h.frame 200 (outside sp (by decide) (by decide))).trans hn
  have sub : Finset.Icc 75 78 ⊆ area p m n := by
    intro x hx
    simp [area] at hx ⊢
    omega
  have beginRow := (row_run sp i h.row h.one stride).mono (next := Inner p s A i n) sub le_rfl
  have ready : Runs W (block nextRow) u 3 (area p m n) (Inner p s A i n) := by
    apply beginRow
    intro t ft post
    refine ⟨⟨h.frame.trans (ft.mono sub), (ft 79 (by decide)).trans h.one,
      post.2.2.trans h.ptr, post.1, ?_⟩,post.2.1⟩
    intro r j hr
    have := sp.high
    exact (ft _ (by simp [addr]; omega)).trans (h.cells r j (by omega))
  apply ready.seq_same
  intro t _ init
  have loop : Runs W (.whilePos 78 (cell kernel)) t (n*(1+(cost+4)+3)+3)
      (area p m n) (Inner p s A i 0) := by
    apply Runs.countdown (r := 78) (I := Inner p s A i) (room sp) (by simp [area])
      sp.cols init (fun _ _ c => c.2)
    · intro k v h'
      exact ⟨h'.1.stable sp,by simpa [Finsupp.update_apply,show ctl = 256 from rfl] using h'.2⟩
    · intro k v hk h'
      exact cell_run sp hn exec i ⟨k,hk⟩ h'
  exact loop.result fun _ _ c => c.1

theorem run (sp : Space W p m n) (hr : 99 < rows.val) (hp : 99 < dst.val)
    (rd : s rows.val = m) (ptr : s dst.val = p) (hn : s 200 = n)
    (exec : Computes W p s A kernel cost) :
    Runs W (text rows dst kernel) s (ticks m n cost) (area p m n) (fun u => TableAt u p A) := by
  apply (start_run sp hr hp rd ptr).seq_same
  intro u fu post
  have init : Outer p s A m u := ⟨fu,post.1,post.2.2,post.2.1,fun i j h => by omega⟩
  have loop : Runs W (.whilePos 76 (row kernel)) u (m*(3+(n*(1+(cost+4)+3)+3)+3)+3)
      (area p m n) (Outer p s A 0) := by
    apply Runs.countdown (r := 76) (I := Outer p s A) (room sp) (by simp [area])
      sp.rows init (fun _ _ c => c.row) (fun _ _ c => c.stable sp)
    intro k v hk h
    exact row_step sp hn exec ⟨k,hk⟩ h
  exact loop.result fun _ _ h i j => h.cells i j (by omega)

#print axioms run
end Grid
end CVPRelease.PivotUse
