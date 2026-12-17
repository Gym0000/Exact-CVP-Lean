import ExactCVP.ReleaseGramRAMDot

/-! # Resident columns and the changing residual -/

namespace CVPRelease.GramRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open GramCore (Column dot blend project)
open Edge (ExactRun Fits RowAt)
open LinftySVP.Algorithm renaming bits → ramBits, addressBits → addrBits, Memory → Mem,
  Program → Prog, State → RamState, run → ramRun

variable {W : Window} {s u : Mem} {p q r m w k : ℕ} {v x y : Column m} {d e l : ℤ}

/-- All three intervals may meet the exclusive limit exactly. The only
separation requirements are for the writable column. -/
structure Layout (W : Window) (p q r m : ℕ) : Prop extends DotLayout W p q m where
  rLow : 257 < r
  rEnd : r+m ≤ W.hi
  pivotFree : Disjoint (rg p m) (rg r m)
  originalFree : Disjoint (rg q m) (rg r m)

theorem Layout.rows (h : Layout W p q r m) : Edge.RowLayout W p r m :=
  ⟨Nat.lt_of_succ_lt h.pLow, Nat.lt_of_succ_lt h.rLow, h.pEnd, h.rEnd⟩

theorem Layout.abi (h : Layout W p q r m) (fr : SameOutside (projectWrites r m) s u) :
    Kept s u := by
  have := h.rLow
  intro a lo hi
  exact fr _ (by rw [mem_projectWrites]; omega)

theorem keep_lambda (hr : 257 < r) (fr : SameOutside (blendWrites r m) s u) :
    u 220 = s 220 := by
  apply fr
  rw [blendWrites, Finset.mem_union, mem_scratch, mem_rg]
  omega

theorem keep_row (hp : 257 < p) (sep : Disjoint (rg p m) (rg r m))
    (fr : SameOutside (projectWrites r m) s u) (h : RowAt s p v) : RowAt u p v := by
  intro i
  have away := Finset.disjoint_left.mp sep
    (show p+i.val ∈ rg p m from mem_rg.mpr ⟨Nat.le_add_right .., by omega⟩)
  rw [mem_rg] at away
  exact (fr _ (by rw [mem_projectWrites]; omega)).trans (h i)

/-- The complete ABI. Cells 216 through 219 may contain any integers. -/
structure Input (p q r : ℕ) (d e : ℤ) (v x y : Column m) (s : Mem) : Prop
    extends DotInput p q v x s where
  residual : s 213 = (r : ℤ)
  denom : s 214 = d
  scale : s 215 = e
  ys : RowAt s r y

theorem Input.replace {z : Column m} (h : Input p q r d e v x y s) (lay : Layout W p q r m)
    (fr : SameOutside (projectWrites r m) s u) (hz : RowAt u r z) :
    Input p q r d e v x z u := by
  have keep := lay.abi fr
  exact ⟨⟨(keep 210 le_rfl (by decide)).trans h.dim,
    (keep 211 (by decide) (by decide)).trans h.pivot,
    (keep 212 (by decide) (by decide)).trans h.original,
    keep_row lay.pLow lay.pivotFree fr h.vs,
    keep_row lay.qLow lay.originalFree fr h.xs⟩,
    (keep 213 (by decide) (by decide)).trans h.residual,
    (keep 214 (by decide) (by decide)).trans h.denom,
    (keep 215 (by decide) (by decide)).trans h.scale, hz⟩

theorem Input.keep (h : Input p q r d e v x y s) (lay : Layout W p q r m)
    (fr : SameOutside dotWrites s u) : Input p q r d e v x y u := by
  have := lay.rLow
  exact h.replace lay (fr.mono Finset.subset_union_left)
    (fun i => (fr _ (by rw [mem_dotWrites]; omega)).trans (h.ys i))

/-- Above the countdown, cells already contain their final values. Below
it, cells still contain exactly the old signed residuals. -/
def mixed (d e l : ℤ) (v y : Column m) (k : ℕ) : Column m :=
  fun i => if k ≤ i.val then blend d e l (y i) (v i) else y i

theorem mixed_start (d e l : ℤ) (v y : Column m) : mixed d e l v y m = y := by
  funext i
  exact ite_eq_right (Nat.not_le_of_gt i.isLt)

theorem mixed_end (d e : ℤ) (v x y : Column m) :
    mixed d e (dot v x) v y 0 = project d e v x y := by
  funext i
  exact ite_eq_left (Nat.zero_le _)

theorem one_cell (hr : 257 < r) (i : Fin m)
    (old : RowAt s r (mixed d e l v y (i.val+1)))
    (fr : SameOutside (insert (r+i.val) scratch) s u)
    (put : u (r+i.val) = blend d e l (y i) (v i)) :
    RowAt u r (mixed d e l v y i.val) := by
  intro j
  by_cases eq : j = i
  · subst j
    simpa [mixed] using put
  · have ne : j.val ≠ i.val := fun h => eq (Fin.ext h)
    have away : r+j.val ∉ insert (r+i.val) scratch := by
      rw [Finset.mem_insert, mem_scratch]
      omega
    rw [fr _ away, old j]
    simp only [mixed, show i.val+1 ≤ j.val ↔ i.val ≤ j.val by omega]

theorem slot_sub (r : ℕ) (i : Fin m) :
    insert (r+i.val) scratch ⊆ blendWrites r m := by
  apply Finset.insert_subset
  · exact Finset.mem_union_right _ (mem_rg.mpr ⟨Nat.le_add_right .., by omega⟩)
  · exact Finset.subset_union_left

end CVPRelease.GramRAM
