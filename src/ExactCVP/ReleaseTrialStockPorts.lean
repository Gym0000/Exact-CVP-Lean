import ExactCVP.ReleaseTrialStockRate

/-! # Signed port widths on every entry path -/

namespace CVPRelease.TrialStock

open LinftySVP.Algorithm (Memory State Program)
open RSA.RAM.Lib (WordsAt)
open CVP.Parameters (Schedule Cost Fits HasRate cold hot labels)
open Spec (Basis Coeff cvpBits)
open Greedy (Tapes replay)
open Edge (TableAt RowAt)
open TrialTable (coldPairs hotPairs copies total)
open GridSwitch (upperBase next)

variable {m n F X : ℕ} {A B : Basis m n} {t : Fin m → ℚ} {x : Tapes n}
    {us : List (Coeff n)} {c : Schedule} {s : State} {u v : Memory}

open LinftySVP.Algorithm (bits)
open InputBounds (W)
open CVP.Parameters (table)

/-- Binary length of the magnitude, including for signed machine words. -/
def Small (w : ℕ) (z : ℤ) := bits z ≤ w

theorem Small.cast {w k : ℕ} (le : k.size ≤ w) : Small w (k:ℤ) := le

theorem Small.of_le {w k : ℕ} (le : k ≤ w) : Small w (k:ℤ) :=
  Small.cast ((Nat.size_le.mpr Nat.lt_two_pow_self).trans le)

theorem signed {i p : ℕ} (h : v i = (p:ℤ)) : v i = (atReg v i:ℤ) := by
  rw [atReg_eq h]; exact h

namespace Stock
variable (h : Stock c A t x us F v)
include h

theorem base_signed (i : ℕ) (hi : Base i) : v i = (atReg v i:ℤ) := by
  obtain ⟨_,_,cols,ch,wire,_⟩ := h.canonical.placement
  have ptr := h.canonical.pointers
  rcases hi with rfl | rfl | rfl | ⟨lo,up⟩ | rfl | rfl | rfl
  · exact signed h.tables.arrays.args.hotBase
  · exact signed h.tables.arrays.args.coldBase
  · exact signed h.tables.base
  · interval_cases i
    · exact signed ptr.matrix
    · exact signed ptr.rhs
    · exact signed ptr.zero
    · exact signed ptr.next
  · exact signed wire
  · exact signed cols
  · exact signed ch

theorem count_le (i : ℕ) (hi : i = 105 ∨ i = 115 ∨ i = 127 ∨ i = 132 ∨ i = 151) :
    v i = (atReg v i:ℤ) ∧ atReg v i ≤ F := by
  have hn := (Regime.runs_iff.mp h.main).rank
  have le : atReg v 105 ≤ atReg v 105 * n := Nat.le_mul_of_pos_right _ (by omega)
  have := h.layout.moves
  have := h.layout.lower
  have := h.layout.upper
  have := h.layout.descriptors
  have := h.layout.short
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact ⟨signed h.moves.full,by omega⟩
  · exact ⟨signed h.tables.arrays.args.hot,by omega⟩
  · exact ⟨signed h.moves.counters.shorter,by omega⟩
  · exact ⟨signed h.tables.arrays.args.cold,by omega⟩
  · exact ⟨signed h.tables.count,by omega⟩

theorem counters (i : ℕ) (lo : 120 ≤ i) (hi : i ≤ 126) :
    Small (width n (cvpBits A t).length) (v i) := by
  have a := h.moves.counters
  have := (room n (cvpBits A t).length).small
  have := GridArgs.nested c n
  interval_cases i
  · rw [a.upper]; exact Small.of_le (by omega)
  · rw [a.lower]; exact Small.of_le (by omega)
  · rw [a.tags]; exact Small.of_le (by omega)
  · rw [a.hotTable,table]; exact Small.of_le (by omega)
  · rw [a.coldTable]; exact Small.of_le (by omega)
  · rw [h.tables.arrays.args.copies]
    exact Small.cast ((TrialTable.copies_bits c n).trans (by omega))
  · rw [a.forest,GridArgs.forest_count]; exact Small.of_le (by omega)

theorem scale :
    Small (width n (cvpBits A t).length) (v 220) ∧
    Small (width n (cvpBits A t).length) (v 243) := by
  rw [h.canonical.scale,h.canonical.original]
  have w := (room n (cvpBits A t).length).wire
  have small : W (cvpBits A t).length ≤ width n (cvpBits A t).length := by omega
  exact ⟨(CacheRAM.wire_den _ _).2.trans (h.wire.trans small),
    (CacheRAM.wire_den _ _).2.trans ((InputBounds.length_le_W _).trans small)⟩

/-- All live low inputs, with no premise on the previous use of any
other low word. In particular 125 is covered even with no hot pairs. -/
theorem port (i : ℕ) (hi : Live i) : bits (v i) ≤ width n (cvpBits A t).length := by
  have cases : Base i ∨ (i = 105 ∨ i = 115 ∨ i = 127 ∨ i = 132 ∨ i = 151) ∨
      (120 ≤ i ∧ i ≤ 126) ∨ i = 220 ∨ i = 231 ∨ i = 240 ∨ i = 241 ∨ i = 242 ∨ i = 243 := by
    unfold Live at hi
    unfold Base
    omega
  have r := room n (cvpBits A t).length
  have rank := r.small
  have wire := r.wire
  have len := InputBounds.length_le_W (cvpBits A t).length
  rcases cases with b | d | ⟨l,u⟩ | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [h.base_signed _ b]
    exact (Nat.size_le_size (h.layout.range _ b).2.le).trans h.frontier
  · obtain ⟨eq,le⟩ := h.count_le _ d
    rw [eq]
    exact (Nat.size_le_size le).trans h.frontier
  · exact h.counters _ l u
  · exact h.scale.1
  · rw [h.moves.level]
    exact Small.of_le ((MoveLimits.bounds h.full t x c).2.1.trans r.level)
  · rw [h.canonical.rank]; exact Small.of_le (by omega)
  · rw [h.canonical.rows]
    exact Small.of_le ((InputBounds.input h.full t).rows.trans (by omega))
  · rw [h.canonical.length]; exact Small.of_le (by omega)
  · exact h.scale.2

end Stock

#print axioms Small
#print axioms Stock.base_signed
#print axioms Stock.count_le
#print axioms Stock.counters
#print axioms Stock.scale
#print axioms Stock.port

end CVPRelease.TrialStock
