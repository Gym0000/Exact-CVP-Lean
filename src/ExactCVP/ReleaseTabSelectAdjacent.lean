import ExactCVP.ReleaseTabSelectSpace

/-! One compact layout. The score and trim ID stores recycle the first
two packing arrays after the last-occurrence pass has returned. -/

namespace CVPRelease.TabSelect

open LinftySVP.Algorithm (Memory Program State run addressBits bits bits_mul_bound)
open LinftySVP.Algorithm.Structured (SameOutside At fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Split (IntTable)
open Edge (Fits FitsTable TableAt RowAt)
open TableRows (distinct select score margin)

/-- The third packing array remains available for original occurrence IDs. -/
def adjacent (base p n u : ℕ) : Buffers :=
  let D := DistinctRows.adjacent base u n
  let out := D.dest + u*n
  let matrix := out + u*n
  ⟨D, matrix, matrix+p*n, D.keys, D.marks, out⟩

def top (base p n u : ℕ) := base + u*n + 3*u + u*n + u*n + p*n + p

theorem top_eq (base p n u : ℕ) :
    top base p n u = base + u*(3*n+3) + p*n + p := by unfold top; ring

variable {W : Window} {base p n u k r : ℕ}

theorem adjacent_layout (hi : 258 ≤ base) (endMem : top base p n u ≤ W.hi) :
    Allocation W (adjacent base p n u) p n u := by
  unfold top at endMem
  have lay : DistinctRows.Layout W (DistinctRows.adjacent base u n) u n n :=
    DistinctRows.Layout.adjacent_layout (by omega) (by omega)
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, lay, ?_, ?_⟩ <;>
    simp only [adjacent, DistinctRows.adjacent, Finset.disjoint_left, scratch,
      Finset.mem_union, DistinctRows.mem_workspace, mem_rg] <;> intros <;> omega

theorem adjacent_workspace (base p n u : ℕ) :
    DistinctRows.workspace (adjacent base p n u).rows u = rg (base+u*n) (3*u) := by
  ext i
  simp only [DistinctRows.mem_workspace, adjacent, DistinctRows.adjacent, mem_rg]
  omega

theorem adjacent_footprint (base p n : ℕ) (hk : k ≤ u) (r : ℕ) :
    footprint (adjacent base p n u) u n k r =
      regs ∪ rg (base+u*n) (3*u) ∪ rg (base+u*n+3*u) (k*n) ∪
        rg (base+u*n+3*u+u*n) (r*n) := by
  rw [footprint_eq, adjacent_workspace]
  ext a
  simp only [adjacent, DistinctRows.adjacent, Finset.mem_union, mem_rg]
  by_cases low : a ∈ regs <;> simp only [low, true_or, false_or]; omega

theorem card_append {E : Finset ℕ} {a d : ℕ} (h : ∀ i ∈ E, i < a) :
    (E ∪ rg a d).card = E.card + d := by
  rw [Finset.card_union_of_disjoint]
  · simp [rg]
  · exact Finset.disjoint_left.mpr fun i hi hin => (h i hi).not_ge (mem_rg.mp hin).1

theorem footprint_card (hi : 258 ≤ base) (hk : k ≤ u) (p n r : ℕ) :
    (footprint (adjacent base p n u) u n k r).card = 51 + 3*u + k*n + r*n := by
  have len := Nat.mul_le_mul_right n hk
  rw [adjacent_footprint base p n hk, card_append, card_append, card_append, regs_card]
  · intro i h
    have := regs_low h
    omega
  · intro i h
    rcases Finset.mem_union.mp h with low | words
    · have := regs_low low
      omega
    · rw [mem_rg] at words
      omega
  · intro i h
    simp only [Finset.mem_union, mem_rg] at h
    rcases h with (low | words) | words
    · have := regs_low low
      omega
    · omega
    · omega

/-- The two tails, raw roots, matrix, target and extra descriptor survive
even intermediate prefixes. -/
structure Preserved (base p n u k r : ℕ) (s v : Memory) : Prop where
  args : ∀ i, 230 ≤ i → i ≤ 239 → v i = s i
  raw : ∀ i < u*n, v (base+i) = s (base+i)
  denseTail : ∀ i, k*n ≤ i → i < u*n →
    v ((adjacent base p n u).rows.dest+i) = s ((adjacent base p n u).rows.dest+i)
  outputTail : ∀ i, r*n ≤ i → i < u*n →
    v ((adjacent base p n u).out+i) = s ((adjacent base p n u).out+i)
  data : ∀ i, (adjacent base p n u).matrix ≤ i → v i = s i

theorem regs_extra {i : ℕ} (lo : 230 ≤ i) (hi : i ≤ 239) : i ∉ regs := by
  intro mem
  rcases Finset.mem_union.mp mem with early | late
  · simp only [earlyRegs, Finset.mem_union, mem_rg, Finset.mem_insert,
      Finset.mem_singleton] at early
    omega
  · have := resident_low late
    omega

theorem preserved {s v : Memory} (hi : 258 ≤ base) (hk : k ≤ u) (hr : r ≤ u)
    (fr : SameOutside (footprint (adjacent base p n u) u n k r) s v) :
    Preserved base p n u k r s v := by
  rw [adjacent_footprint base p n hk] at fr
  have kd := Nat.mul_le_mul_right n hk
  have rd := Nat.mul_le_mul_right n hr
  constructor
  · intro i lo up
    apply fr
    simp only [Finset.mem_union, mem_rg, regs_extra lo up, false_or]
    omega
  all_goals
    try simp only [adjacent, DistinctRows.adjacent]
    intros
    apply fr
    simp only [Finset.mem_union, mem_rg]
    have low (i : ℕ) (h : 256 < i) : i ∉ regs := fun m => h.not_ge (regs_low m)
    rw [or_iff_right (low _ (by omega))]
    omega

#print axioms adjacent
#print axioms adjacent_layout
#print axioms footprint_card
#print axioms preserved

end CVPRelease.TabSelect
