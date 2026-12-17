import ExactCVP.ReleaseRectEnvelopeBoundary

/-! # Empty traversal, zero stride, rounded sides, and large addresses -/
namespace CVPRelease.RectEnvelope.Boundary

open CVP.Parameters (paper paper_fits)
open LinftySVP.Algorithm (Program init_wellFormed)
open RectSetup.Boundary (flat flatState flatRaw emptyImages zeros repeated)

/-- A nonempty rectangle with zero-dimensional rows and a Y count
larger than every input address. The call spends the entire limit. -/
theorem zero_stride (old : ℕ → ℤ) {Z : Program} {T : ℕ → ℕ} {K : ℕ}
    (calls : Signed.Calls Z T)
    (rate : ∀ j : ℕ, 2 ≤ j → (T j : ℝ) ≤ K * (j : ℝ) ^ (3 - 1/648 : ℝ)) :
    let s := flatState 0 512 old
    debit paper 0 512 1 1 = Meter.limit paper 0 ∧
    Meter.limit paper 0 < debit paper 0 513 1 1 ∧
    ∃ μ, Paid (host Z) Z T paper K 0 0 2 9 269 512 269 (flat 0 512)
      (emptyImages 0) (zeros 0) (repeated 0 512 (by decide)) 0 s μ ∧
      ∀ y ∈ μ.support, y.state.time + 1 ≤ s.time + 513 * Unit paper K Z 0 0 0 0 2 9 ∧
        ∃ j : ℕ, y.state.mem 111 = (j : ℤ) ∧ Guest.Clean j y.state.mem ∧
          Cursor paper 0 0 0 0 9 269 0 j := by
  intro s
  have data : (emptyImages 0).Bounded 0 :=
    ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  have words : RecoverRows.Width (zeros 0) (repeated 0 512 (by decide)) 0 0 :=
    ⟨fun _ i => Fin.elim0 i, fun _ i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  have cur : Cursor paper 0 0 0 0 9 269 512 269 := Cursor.initial (by decide) (by decide)
  obtain ⟨μ, paid⟩ := execute (s := s) (P := 2) paper_fits calls rate
    (flatRaw 0 512 (by decide) old) rfl (init_wellFormed s.mem) (here Z).1
    (by constructor <;> decide) data words (by change (2 : ℕ).size ≤ 2; decide) cur
    le_rfl (by decide) (by decide)
  refine ⟨by decide, by decide, μ, paid, ?_⟩
  intro y hy
  have out := paid.all y hy
  obtain ⟨j, ptr, _, _, _, clean, _, next, _⟩ := out.tail
  exact ⟨out.time, j, ptr, clean, next⟩

/-- The side doubles at ten. At twenty, the independent ceilings of
5, 9, and 8 are 2, 3, and 2. -/
theorem partial_blocks : debit paper 9 2 3 1 = 6 ∧ debit paper 10 2 3 1 = 16 ∧
    TileCount.volume 20 8 (5,9) = 12 ∧ debit paper 20 8 5 9 = 768 ∧
    debit paper 20 0 5 9 = 0 := by decide

/-- Two identical groups are paid, then a short balance stops the loop.
The last, cheaper item is never tried. -/
theorem rejected_suffix :
    let cost := Debit.charge paper 10 2
    let rows := [(3,1),(3,1),(3,1),(1,1)]
    OnlineLimit.paid cost rows 33 = [(3,1),(3,1)] ∧
    (OnlineLimit.paid cost rows 33 |>.map cost).sum = 32 ∧
    OnlineLimit.paid cost rows 15 = [] ∧
    OnlineLimit.paid cost rows 16 = [(3,1)] := by decide

theorem empty (H Z : Program) (T : ℕ → ℕ) (K n m g w P F : ℕ) :
    let xs : List (Visit H Z T paper K n m g w P) := []
    Chain F xs F ∧ spent xs = 0 ∧ (xs.map Visit.bill).sum = 0 ∧
      Cursor paper n m g w F.size F 0 F :=
  ⟨.nil _, rfl, rfl, .initial le_rfl (Nat.zero_le _)⟩

/-- Exponential counts, independent row cardinalities, and large PC
and address values. No schedule list is generated for this test. -/
theorem large_counts (K : ℕ) (Z : Program) (p : RectSetup.Bank)
    (free : p.free = 2^400 + 66) :
    Counts paper 200 (2^65) (2^70) (2^68) (2^190) ∧
    debit paper 200 (2^68) (2^65) (2^70) = 2^203 ∧
    2^203 ≤ Meter.limit paper 200 ∧
    RectSetup.bill paper K p 200 (2^65) (2^70) (2^68) 233 (2^190)
        (projected 200 500 311) 311 (2^300) Z ≤
      (1 + 2^203) * Unit paper K Z 200 233 500 311 301 401 := by
  have counts : Counts paper 200 (2^65) (2^70) (2^68) (2^190) := by constructor <;> decide
  have cost : debit paper 200 (2^68) (2^65) (2^70) = 2^203 := by decide
  have cur : Cursor paper 200 233 500 311 401 (2^400) (2^203) (2^400) :=
    Cursor.initial (by rw [Nat.size_pow]) (by decide)
  have bits := cur.entry (by positivity) free.le
  refine ⟨counts, cost, by decide, ?_⟩
  rw [← cost, debit_eq]
  exact bill_le counts (by rw [Nat.size_pow]) bits le_rfl le_rfl K Z

/-- A large incoming cursor contributes its bit length only once, even
with a full balance worth of allocations. -/
theorem last_cursor (n m g w k : ℕ) :
    let endAt := 2^k + Meter.limit paper n * capacity paper n m g w
    endAt.size ≤ cursorBits paper n m g w (k+1) ∧
    endAt.size ≤ k + 1 + (n + 10) +
      (3 * (n + 10) + 12 * (n + m + 1) + 6 * projected n g w + n + 46) + 1 := by
  intro endAt
  have h : endAt.size ≤ cursorBits paper n m g w (k+1) :=
    cursor_le (base := 2^k) (by rw [Nat.size_pow]) le_rfl
  refine ⟨h, h.trans ?_⟩
  rw [cursorBits_eq]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left (count_size ..) _)
    (capacity_size ..)) _

#print axioms zero_stride
#print axioms partial_blocks
#print axioms rejected_suffix
#print axioms empty
#print axioms large_counts
#print axioms last_cursor

end CVPRelease.RectEnvelope.Boundary
