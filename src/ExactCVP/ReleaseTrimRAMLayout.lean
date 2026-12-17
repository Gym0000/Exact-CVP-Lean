import ExactCVP.ReleaseTrimRAMOrder

/-! Register and address budgets for the index pass. -/
namespace CVPRelease.TrimRAM
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (Fits FitsTable RowAt TableAt ExactRun)
open Split (IntTable)
open LinftySVP.Algorithm (Memory bits Program State run bits_add_bound bits_mul_bound bits_sub_bound)

variable {W : Window} {s y : Memory} {c : Params} {u w k : ℕ} {f : Fin u → ℤ}

def regs : Finset ℕ := rg 20 27 ∪ {220,256}
def indexWrites (c : Params) (u : ℕ) := regs ∪ rg c.ids u
def scanRegs : Finset ℕ := rg 40 7 ∪ {256}
def scanWrites (c : Params) (u : ℕ) := scanRegs ∪ rg c.ids u

theorem mem_regs {i : ℕ} : i ∈ regs ↔ (20 ≤ i ∧ i < 47) ∨ i = 220 ∨ i = 256 := by
  simp only [regs, Finset.mem_union, mem_rg, Finset.mem_insert, Finset.mem_singleton]

theorem mem_scanRegs {i : ℕ} : i ∈ scanRegs ↔ (40 ≤ i ∧ i < 47) ∨ i = 256 := by
  simp only [scanRegs, Finset.mem_union, mem_rg, Finset.mem_singleton]

theorem mem_indexWrites {i : ℕ} :
    i ∈ indexWrites c u ↔ ((20 ≤ i ∧ i < 47) ∨ i = 220 ∨ i = 256) ∨
      (c.ids ≤ i ∧ i < c.ids + u) := by
  rw [indexWrites, Finset.mem_union, mem_regs, mem_rg]

theorem mem_scanWrites {i : ℕ} :
    i ∈ scanWrites c u ↔ ((40 ≤ i ∧ i < 47) ∨ i = 256) ∨
      (c.ids ≤ i ∧ i < c.ids + u) := by
  rw [scanWrites, Finset.mem_union, mem_scanRegs, mem_rg]

theorem scan_subset : scanWrites c u ⊆ indexWrites c u := by
  intro i hi
  rw [mem_scanWrites] at hi
  rw [mem_indexWrites]
  omega

structure Layout (W : Window) (c : Params) (u w : ℕ) : Prop where
  scoreHigh : 258 ≤ c.scores
  idsHigh : 258 ≤ c.ids
  scoreEnd : c.scores + u ≤ W.hi
  idsEnd : c.ids + u ≤ W.hi
  free : Disjoint (rg c.scores u) (rg c.ids u)
  wide : c.exp + 3*w + 10 ≤ W.width

structure Input (c : Params) (f : Fin u → ℤ) (s : Memory) : Prop where
  resident : ScoreRAM.Resident c.scores f s
  a : s 200 = (c.a : ℤ)
  d : s 201 = (c.d : ℤ)
  e : s 202 = c.e
  b : s 203 = c.b
  q : s 204 = c.q
  ids : s 217 = (c.ids : ℤ)

structure Bounds (c : Params) (f : Fin u → ℤ) (w : ℕ) : Prop where
  scores : Fits w f
  e : bits c.e ≤ w
  b : bits c.b ≤ w
  q : bits c.q ≤ w

theorem Layout.room (h : Layout W c u w) : 256 < W.hi := by
  have := h.idsHigh
  have := h.idsEnd
  omega

theorem Layout.count (h : Layout W c u w) : u ≤ W.hi :=
  (Nat.le_add_left ..).trans h.scoreEnd

theorem Layout.budget (h : Layout W c u w) : BudgetGate.Room W c.exp (3*w) :=
  ⟨h.room, h.wide⟩

theorem Layout.words (h : Layout W c u w) : 3*w+4 ≤ (W.env 0).width := by
  have := h.wide
  simp only [Window.env]
  omega

theorem Layout.one (h : Layout W c u w) : bits (1 : ℤ) ≤ (W.env 0).width :=
  address_word (i := 1) (by have := h.room; omega)

theorem Input.keep (h : Input c f s) (l : Layout W c u w)
    (fr : SameOutside (indexWrites c u) s y) : Input c f y := by
  have := l.idsHigh
  have fixed (i : ℕ) (lo : 200 ≤ i) (hi : i ≤ 218) : y i = s i :=
    fr i (by rw [mem_indexWrites]; omega)
  refine ⟨⟨(fixed 215 (by decide) (by decide)).trans h.resident.count,
    (fixed 216 (by decide) (by decide)).trans h.resident.base, ?_⟩,
    (fixed 200 (by decide) (by decide)).trans h.a, (fixed 201 (by decide) (by decide)).trans h.d,
    (fixed 202 (by decide) (by decide)).trans h.e, (fixed 203 (by decide) (by decide)).trans h.b,
    (fixed 204 (by decide) (by decide)).trans h.q, (fixed 217 (by decide) (by decide)).trans h.ids⟩
  intro i
  have hi := l.scoreHigh
  have free := Finset.disjoint_left.mp l.free
    (show c.scores+i.val ∈ rg c.scores u from mem_rg.mpr ⟨Nat.le_add_right .., by omega⟩)
  rw [mem_rg] at free
  exact (fr _ (by rw [mem_indexWrites]; omega)).trans (h.resident.data i)

/-- Physical representation of a dense prefix of occurrence IDs. -/
def IDsAt (s : Memory) (base : ℕ) (is : List (Fin u)) : Prop :=
  ∀ j (hj : j < is.length), s (base+j) = (is[j].val : ℤ)

theorem IDsAt.append {base : ℕ} {is : List (Fin u)} {i : Fin u}
    (old : IDsAt s base is) (fresh : s (base+is.length) = (i.val : ℤ)) :
    IDsAt s base (is ++ [i]) := by
  intro j hj
  by_cases h : j < is.length
  · rw [List.getElem_append_left h, old _ h]
  · have eq : j = is.length := by
      simp only [List.length_append, List.length_cons,
      List.length_nil] at hj
      omega
    subst j
    rw [List.getElem_append_right le_rfl]
    simpa using fresh

theorem IDsAt.keep {is : List (Fin u)} (h : IDsAt s c.ids is) (high : 258 ≤ c.ids)
    (fr : SameOutside scanRegs s y) : IDsAt y c.ids is :=
  fun j hj => (fr _ (by rw [mem_scanRegs]; omega)).trans (h j hj)

theorem Bounds.rhs (h : Bounds c f w) : bits c.rhs ≤ 3*w := by
  unfold Params.rhs
  have := bits_mul_bound c.e c.e
  have := h.e
  have := h.b
  exact (bits_mul_bound _ _).trans (by omega)

theorem Bounds.low (h : Bounds c f w) : bits (minimum f) ≤ w := by
  by_cases hu : 0 < u
  · have ne : (Finset.univ : Finset (Fin u)).Nonempty := ⟨⟨0,hu⟩, Finset.mem_univ _⟩
    obtain ⟨i, _, eq⟩ := Finset.exists_mem_eq_inf' ne f
    rw [minimum, dite_eq_left hu, eq]
    exact h.scores i
  · rw [minimum, dite_eq_right hu]
    exact Nat.zero_le _

theorem Bounds.left (h : Bounds c f w) (i : Fin u) :
    bits ((f i - minimum f)*c.q) ≤ 3*w+1 := by
  have := bits_sub_bound _ _ (h.scores i) h.low
  have := h.q
  exact (bits_mul_bound _ _).trans (by omega)

theorem Bounds.slack (h : Bounds c f w) (i : Fin u) :
    bits (c.rhs - (f i - minimum f)*c.q) ≤ 3*w+2 :=
  bits_sub_bound _ _ (Nat.le_succ_of_le h.rhs) (h.left i)

theorem Bounds.test (h : Bounds c f w) (i : Fin u) :
    bits (c.rhs - (f i - minimum f)*c.q + 1) ≤ 3*w+3 :=
  bits_add_bound _ _ (h.slack i) (show bits (1 : ℤ) ≤ 3*w+2 from
    (show bits (1 : ℤ) ≤ 1 by decide).trans (by omega))

end CVPRelease.TrimRAM
