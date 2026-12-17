import ExactCVP.ReleaseGroupBuildRun

/-! # Exact size of the permitted write set -/

namespace CVPRelease.GroupBuild

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (TableAt RowAt Fits FitsTable ExactRun)
open Split (IntTable)
open LabelMaterial (Pairs)
open GroupSlice (packed records)
open TileRows (chosen)

variable {x : Sources} {u r v m n g i : ℕ}

/-- Fixed low register reservation, including compiler control. -/
def bankWords : Finset ℕ :=
  rg 20 10 ∪ rg 200 9 ∪ rg 213 4 ∪ {219} ∪ rg 225 3 ∪ rg 229 18 ∪ {249,256}

theorem mem_bank : i ∈ bankWords ↔ Low i := by
  simp only [bankWords, Low, Finset.mem_union, mem_rg, Finset.mem_insert, Finset.mem_singleton]
  omega

theorem bank_card : bankWords.card = 47 := by decide

theorem bank_subset (x : Sources) (r v m n g : ℕ) : bankWords ⊆ writes x r v m n g := by
  have sub : bankWords ⊆ rowRegs ∪ (LabelMaterial.scratch ∪ orderRegs) := by
    intro a ha
    rw [mem_bank, Low] at ha
    simp only [rowRegs, orderRegs, LabelMaterial.scratch_cells, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton, mem_rg]
    omega
  intro i hi
  rcases Finset.mem_union.mp (sub hi) with old | rest
  · exact Finset.mem_union_left _ old
  apply Finset.mem_union_right
  rcases Finset.mem_union.mp rest with left | right
  · apply Finset.mem_union_left
    apply Finset.mem_union_left
    rw [LabelMaterial.writes_eq]
    exact Finset.mem_union_left _ left
  · exact Finset.mem_union_right _ (Finset.mem_union_left _ right)

/-- No padding between the reserved arrays. The chronological descriptor
suffix past the g occupied pairs is outside this particular frame. -/
theorem write_iff : i ∈ writes x r v m n g ↔ Low i ∨
    x.d ≤ i ∧ i < (plan x r v m n).desc + 2*g := by
  refine ⟨write_location, ?_⟩
  rintro (reg | hi)
  · exact bank_subset x r v m n g (mem_bank.mpr reg)
  have data : i ∈ OtherRows.priorOutputs (plan x r v m n).left r m n ∨
      i ∈ OtherRows.payload (plan x r v m n).right v m n ∨
      i ∈ (plan x r v m n).orderWrites r g := by
    simp only [OtherRows.priorOutputs, LabelMaterial.gathered, LabelMaterial.products,
      LabelMaterial.vectors, LabelMaterial.both, OtherRows.payload, Plan.orderWrites,
      GroupOrder.mem_writes, Finset.mem_union, mem_rg, plan] at hi ⊢
    omega
  apply Finset.mem_union_right
  rcases data with old | new | order
  · apply Finset.mem_union_left
    apply Finset.mem_union_left
    rw [LabelMaterial.writes_eq]
    exact Finset.mem_union_right _ old
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ new))
  · exact Finset.mem_union_right _ (Finset.mem_union_right _ order)

def occupied (r v m n g : ℕ) := r*(2*n+2*m+4) + n + v*m + 2*g

theorem writes_eq (x : Sources) (r v m n g : ℕ) :
    writes x r v m n g = bankWords ∪ rg x.d (occupied r v m n g) := by
  have endpt : (plan x r v m n).desc + 2*g = x.d + occupied r v m n g := by
    simp only [plan, occupied]
    ring
  ext i
  rw [write_iff, Finset.mem_union, mem_bank, mem_rg, endpt]

theorem writes_card (b : Space x u r v m n) (g : ℕ) :
    (writes x r v m n g).card = 47 + occupied r v m n g := by
  have sep : Disjoint bankWords (rg x.d (occupied r v m n g)) := by
    refine Finset.disjoint_left.mpr fun i h e => ?_
    rw [mem_bank, Low] at h
    have := (mem_rg.mp e).1
    have := b.start
    omega
  rw [writes_eq, Finset.card_union_of_disjoint sep, bank_card]
  simp [rg]

theorem reserve (r v m n g : ℕ) (hg : g ≤ r) :
    occupied r v m n g + 2*(r-g) = space r v m n := by
  have eq : r*(2*n+2*m+6) = r*(2*n+2*m+4) + 2*r := by ring
  rw [space, occupied, eq]
  omega

#print axioms bank_card
#print axioms occupied
#print axioms writes_eq
#print axioms writes_card
#print axioms reserve

end CVPRelease.GroupBuild
