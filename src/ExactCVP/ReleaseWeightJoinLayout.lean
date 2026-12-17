import ExactCVP.ReleaseWeightJoinText

/-! # Resident inputs and disjoint adjacent ranges -/

namespace CVPRelease.WeightJoin

open LinftySVP.Algorithm (Memory bits addressBits State Program Instr run instructionCost space init)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open WeighAll (Fraction)
open Spec (Basis Coeff)

variable {W : Window} {s u : Memory} {p o m h N b : ℕ} {D : ℤ} {Q : ℚ}
  {X : Split.IntTable m h} {y : Fin m → ℤ} {Z : Split.IntTable N h}

/-- One exclusive upper bound suffices for the entire output area. -/
structure Area (W : Window) (o N : ℕ) : Prop where
  high : 258 ≤ o
  top : limit o N ≤ W.hi

theorem Area.room (a : Area W o N) : 256 < W.hi := by
  have := a.high
  have := a.top
  unfold limit sums weights pairs at this
  omega

theorem Area.fit (a : Area W o N) : o + 5*N ≤ W.hi := by
  have := a.top
  unfold limit sums weights pairs at this
  omega

theorem Area.layout (a : Area W o N) :
    WeighAll.FullLayout W (pairs o N) (weights o N) (sums o N) N := by
  have := a.high
  have := a.fit
  refine ⟨⟨⟨?_, ?_⟩, ?_, Or.inl le_rfl, ?_⟩, ?_, Or.inl ?_, Or.inl le_rfl, a.top⟩
  all_goals
    simp only [sums, weights, pairs]
    omega

theorem score_layout (high : 258 ≤ p) (top : limit (scoreBase p m h N) N ≤ W.hi) :
    ScoreRAM.TableLayout W p (targetBase p m h) (rowBase p m h) (scoreBase p m h N) m h N := by
  rw [limit_eq] at top
  unfold scoreBase rowBase targetBase
  refine ⟨high, by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
  all_goals
    apply Finset.disjoint_left.mpr
    simp only [mem_rg]
    intro a left right
    omega

/-- No output addresses, derived scales or scratch values are required from the caller. -/
structure Header (p m h N : ℕ) (D : ℤ) (Q : ℚ) (b : ℕ) (s : Memory) : Prop where
  rows : s 230 = (m : ℤ)
  stride : s 231 = (h : ℤ)
  base : s 232 = (p : ℤ)
  count : s 233 = (N : ℤ)
  scale : s 234 = D
  precision : s 235 = (b : ℤ)
  num : s 217 = Q.num
  den : s 218 = (Q.den : ℤ)

/-- The complete entry interface. All coefficient IDs are in the list order. -/
structure Entry (p : ℕ) (X : Split.IntTable m h) (y : Fin m → ℤ) (Z : Split.IntTable N h)
    (D : ℤ) (Q : ℚ) (b : ℕ) (s : Memory) : Prop where
  header : Header p m h N D Q b s
  matrix : Edge.TableAt s p X
  target : Edge.RowAt s (targetBase p m h) y
  children : Edge.TableAt s (rowBase p m h) Z

theorem prepare_sub (o N : ℕ) : prepareWrites o N ⊆ writes o N := Finset.subset_union_left

theorem Entry.keep (entry : Entry p X y Z D Q b s) (high : 258 ≤ p)
    (fr : SameOutside (writes (scoreBase p m h N) N) s u) :
    Entry p X y Z D Q b u := by
  have lo : 258 ≤ scoreBase p m h N := by unfold scoreBase rowBase targetBase; omega
  have bank (i : ℕ) (ok : i = 217 ∨ i = 218 ∨ 230 ≤ i ∧ i ≤ 235) : u i = s i :=
    fr _ (by rw [mem_writes]; omega)
  have same (i : ℕ) (l : p ≤ i) (r : i < scoreBase p m h N) : u i = s i :=
    fr _ (by rw [mem_writes]; omega)
  have hd := entry.header
  refine ⟨⟨(bank 230 (by decide)).trans hd.rows, (bank 231 (by decide)).trans hd.stride,
    (bank 232 (by decide)).trans hd.base, (bank 233 (by decide)).trans hd.count,
    (bank 234 (by decide)).trans hd.scale, (bank 235 (by decide)).trans hd.precision,
    (bank 217 (by decide)).trans hd.num, (bank 218 (by decide)).trans hd.den⟩, ?_, ?_, ?_⟩
  · intro i j
    have := Edge.flat_bound i j
    refine (same _ (by omega) ?_).trans (entry.matrix i j)
    unfold scoreBase rowBase targetBase
    omega
  · intro i
    refine (same _ ?_ ?_).trans (entry.target i)
    · unfold targetBase
      omega
    · unfold scoreBase rowBase
      omega
  · intro i j
    have := Edge.flat_bound i j
    refine (same _ ?_ ?_).trans (entry.children i j)
    · unfold rowBase targetBase
      omega
    · unfold scoreBase
      omega

/-- Exact high frame, including arbitrary unused memory past the last word. -/
theorem high_frame (fr : SameOutside (writes o N) s u) (i : ℕ)
    (hi : 257 ≤ i) (outside : i < o ∨ limit o N ≤ i) : u i = s i :=
  fr i (by rw [mem_writes]; omega)

#print axioms Area.room
#print axioms Area.fit
#print axioms Area.layout
#print axioms prepare_sub
#print axioms high_frame
#print axioms score_layout
#print axioms Entry.keep
end CVPRelease.WeightJoin
