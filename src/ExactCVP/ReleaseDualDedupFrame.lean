import ExactCVP.ReleaseDualDedupAdapters

/-! # Precise destination prefixes and inter-pass preservation -/

namespace CVPRelease.DualDedup

open LinftySVP.Algorithm (Memory Program State bits addressBits run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Split (IntTable)
open DedupPayload (autoDedup dataWidth autoTicksFor autoRate)
open LabelMaterial (Pairs IdsAt idTable mids deltas)
open Edge (TableAt FitsTable)

variable {W : Window} {x y p F r m u n a k : ℕ} {s v z : Memory}
  {X Y : IntTable r m} {D : IntTable r 2}

/-- High cells that may change during one pass. Unused row and ID capacity is excluded. -/
def touched (F : ℕ) (X : IntTable r m) :=
  rg F (3*r) ∪ rg (rows F r) ((kept X).length*m) ∪
    rg (payload F r m) ((kept X).length*2)

theorem mem_touched : a ∈ touched F X ↔
    (F ≤ a ∧ a < rows F r) ∨
    (rows F r ≤ a ∧ a < rows F r+(kept X).length*m) ∨
    (payload F r m ≤ a ∧ a < payload F r m+(kept X).length*2) := by
  simp only [touched, Finset.mem_union, mem_rg, rows, positions]
  omega

theorem touched_bounds (h : a ∈ touched F X) : F ≤ a ∧ a < advance F r m := by
  have := Nat.mul_le_mul_right m (kept_le X)
  have := kept_le X
  rw [mem_touched] at h
  simp only [advance, payload, rows, positions] at h ⊢
  omega

theorem mem_passWrites : a ∈ passWrites x F X ↔
    (20 ≤ a ∧ a < 30) ∨ (200 ≤ a ∧ a ≤ 206) ∨ a = 213 ∨
    (215 ≤ a ∧ a ≤ 219) ∨ a = 221 ∨ a = 234 ∨ a = 256 ∨ a ∈ touched F X := by
  simp only [passWrites, Finset.mem_union, allocRegs, DedupPayload.autoWrites,
    Finset.mem_insert, Finset.mem_singleton, DedupPayload.mem_writes,
    DistinctRows.mem_workspace, bases, mem_touched, mem_rg, rows, positions]
  omega

theorem mem_writes : a ∈ writes x y F X Y ↔
    (20 ≤ a ∧ a < 30) ∨ (200 ≤ a ∧ a ≤ 206) ∨ (210 ≤ a ∧ a ≤ 221) ∨
    (234 ≤ a ∧ a ≤ 238) ∨ a = 256 ∨ a ∈ touched F X ∨ a ∈ touched (advance F r m) Y := by
  by_cases hx : a ∈ touched F X
  · simp only [writes, Finset.mem_union, mem_passWrites, hx, or_true, true_or]
  by_cases hy : a ∈ touched (advance F r m) Y
  · simp only [writes, Finset.mem_union, mem_passWrites, hy, or_true]
  simp only [writes, Finset.mem_union, enterRegs, switchRegs,
    Finset.mem_insert, Finset.mem_singleton, mem_passWrites, hx, hy, or_false]
  omega

/-- The input region, the unallocated suffix, and the entire caller bank survive. -/
structure Preserved (F : ℕ) {r m : ℕ} (X Y : IntTable r m) (s v : Memory) : Prop where
  caller : ∀ a, 120 ≤ a → a < 200 → v a = s a
  prior : ∀ a, 256 < a → a < F → v a = s a
  future : ∀ a, finish F r m ≤ a → v a = s a
  high : ∀ a, 256 < a → a ∉ touched F X → a ∉ touched (advance F r m) Y → v a = s a

theorem preserved (hi : 256 < F) (fr : SameOutside (writes x y F X Y) s v) :
    Preserved F X Y s v := by
  have le := le_advance F r m
  have last := le_advance (advance F r m) r m
  have keep (i : ℕ) (lo : 256 < i) (hx : i ∉ touched F X)
      (hy : i ∉ touched (advance F r m) Y) : v i = s i :=
    fr i (by simp only [mem_writes, hx, hy, or_false]; omega)
  refine ⟨?_, ?_, ?_, keep⟩
  · intro i lo up
    apply fr
    rw [mem_writes]
    exact fun h => by
      have hx : i ∉ touched F X := fun e => by have := touched_bounds e; omega
      have hy : i ∉ touched (advance F r m) Y := fun e => by have := touched_bounds e; omega
      simp only [hx, hy, or_false] at h
      omega
  · intro i lo up
    exact keep i lo (fun e => up.not_ge (touched_bounds e).1)
      (fun e => up.not_ge (le.trans (touched_bounds e).1))
  · intro i up
    unfold finish at up
    exact keep i (by omega) (fun e => (touched_bounds e).2.not_ge (last.trans up))
      (fun e => (touched_bounds e).2.not_ge up)

theorem pass_prior (fr : SameOutside (passWrites x F X) s v) (i : ℕ)
    (hi : 256 < i) (lt : i < F) : v i = s i := by
  have miss : i ∉ touched F X := fun e => lt.not_ge (touched_bounds e).1
  exact fr _ (by simp only [mem_passWrites, miss, or_false]; omega)

theorem pass_saved (hi : 256 < F) (fr : SameOutside (passWrites x F X) s v)
    (i : ℕ) (lo : 222 ≤ i) (up : i < 256) (ne : i ≠ 234) : v i = s i := by
  have miss : i ∉ touched F X := fun e => by have := touched_bounds e; omega
  exact fr _ (by simp only [mem_passWrites, miss, or_false]; omega)

theorem before_table {d : ℕ} {T : IntTable r d} (h : Before F a (r*d))
    (prior : ∀ i, 256 < i → i < F → v i = s i) (t : TableAt s a T) : TableAt v a T := by
  intro i j
  have := Edge.flat_bound i j
  have := h.high
  have := h.bound
  exact (prior _ (by omega) (by omega)).trans (t i j)

theorem enter_high (fr : SameOutside enterRegs s v) (i : ℕ) (hi : 256 < i) : v i = s i :=
  fr _ (by simp only [enterRegs, Finset.mem_insert, Finset.mem_singleton]; omega)

theorem alloc_high (fr : SameOutside allocRegs s v) (i : ℕ) (hi : 256 < i) : v i = s i :=
  fr _ (by simp only [allocRegs, Finset.mem_insert, Finset.mem_singleton]; omega)

theorem switch_high (fr : SameOutside switchRegs s v) (i : ℕ) (hi : 256 < i) : v i = s i :=
  fr _ (by simp only [switchRegs, Finset.mem_insert, Finset.mem_singleton]; omega)

/-- Physical contents independent of the register used for the length. The two
tables share the position in each slot. -/
structure Dense (F : ℕ) {r m : ℕ} (X : IntTable r m) (D : IntTable r 2) (s : Memory) : Prop where
  pos : ∀ j : Fin (kept X).length, s (positions F r+j.val) = (((kept X).get j).val : ℤ)
  data : TableAt s (rows F r) (X ∘ (kept X).get)
  ids : TableAt s (payload F r m) (D ∘ (kept X).get)

theorem Dense.keep (h : Dense F X D s) (hi : 256 < F)
    (prior : ∀ i, 256 < i → i < advance F r m → v i = s i) : Dense F X D v := by
  have le := kept_le X
  have := Nat.mul_le_mul_right m le
  refine ⟨?_, before_table ⟨?_, ?_⟩ prior h.data, before_table ⟨?_, ?_⟩ prior h.ids⟩
  · intro j
    have := j.isLt
    exact (prior _ (by unfold positions; omega)
      (by unfold advance payload rows positions; omega)).trans (h.pos j)
  all_goals simp only [advance, payload, rows, positions]; omega

#print axioms mem_touched
#print axioms touched_bounds
#print axioms mem_passWrites
#print axioms mem_writes
#print axioms preserved
#print axioms pass_prior
#print axioms pass_saved
#print axioms before_table
#print axioms enter_high
#print axioms alloc_high
#print axioms switch_high
#print axioms Dense.keep

end CVPRelease.DualDedup
