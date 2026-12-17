import ExactCVP.ReleaseVacantRateCost

/-! # Ordered outputs of the actual empty-child draw and the counted buffer -/

namespace CVPRelease.VacantRate
open ForestArgs (Args rowWords)
open ForestLoop (Batch Ready cursor)
open VacantForest (reserve)
open LinftySVP.Algorithm (Memory State)
open GDD.Prob (iidList iidList_succ iidList_zero)

variable {x : Args} {b : ℕ}

/-- The root values are zero, but their multiplicities are random. -/
theorem tree_list (t : Batch) {xs : List t.Row} (hx : xs ∈ (VacantForest.law t).support) :
    xs.length ≤ t.cap ∧ ∀ v ∈ xs, v = 0 := by
  let a := VacantForest.args t 0 0 0
  change xs ∈ a.rootLaw.support at hx
  rw [← a.roots_law] at hx
  obtain ⟨y,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
  refine ⟨a.cap y, ?_⟩
  intro v hv
  have fit := PeelRAM.answer_fits (a.source y) a.B v hv
  rw [a.coeff y] at fit
  funext i
  have hz : (v i).natAbs.size ≤ 0 := fit i
  exact Int.natAbs_eq_zero.mp (Nat.size_eq_zero.mp (Nat.eq_zero_of_le_zero hz))

theorem history (t : Batch) (r : ℕ) {ys : List (List t.Row)}
    (hy : ys ∈ (iidList (α := List t.Row) (VacantForest.law t) r).support) :
    ys.flatten.length ≤ r*t.cap ∧ ∀ v ∈ ys.flatten, v = 0 := by
  let draw : PMF (List t.Row) := VacantForest.law t
  change ys ∈ (iidList draw r).support at hy
  induction r generalizing ys with
  | zero =>
    rw [iidList_zero, PMF.mem_support_pure_iff] at hy
    simp [hy]
  | succ r ih =>
    rw [iidList_succ, PMF.mem_support_bind_iff] at hy
    obtain ⟨xs,hx,ht⟩ := hy
    obtain ⟨zs,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp ht
    obtain ⟨len,rows⟩ := tree_list t hx
    obtain ⟨tail,zeros⟩ := ih hz
    rw [List.flatten_cons, List.length_append, Nat.succ_mul, Nat.add_comm (r*t.cap)]
    refine ⟨Nat.add_le_add len tail, fun v hv => ?_⟩
    exact (List.mem_append.mp hv).elim (rows v) (zeros v)

abbrev Rows (x : Args) := List (Batch.fromArgs x).Row

noncomputable def answer (x : Args) :=
  (iidList (α := Rows x) (VacantForest.law (Batch.fromArgs x)) x.reps).map List.flatten

/-- All input words, with no validity, placement or cleanliness hypothesis. -/
theorem list_bounds (h : Bounds x b) {xs : Rows x} (hx : xs ∈ (answer x).support) :
    xs.length ≤ x.reps*x.cap ∧ xs.length < Capacity b ∧ xs.length.size ≤ 23*scale b ∧
    (rowWords xs).length < Capacity b ∧ ∀ v ∈ xs, v = 0 := by
  obtain ⟨ys,hy,rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
  obtain ⟨len,rows⟩ := history (Batch.fromArgs x) x.reps hy
  refine ⟨len, len.trans_lt h.slots_lt, (Nat.size_le_size len).trans h.slots_bits, ?_, rows⟩
  rw [ForestArgs.rowWords_length]
  exact ((Nat.mul_le_mul_right _ len).trans (Nat.le_add_right ..)).trans_lt h.allocation_lt

/-- The same bounds hold at the guard after any number of turns.
The register at 117 counts occurrences even when a row occupies no words. -/
theorem ready_bounds (h : Bounds x b) {m : Memory} {left : ℕ} {xs : Rows x} {z : State}
    (r : Ready (Batch.fromArgs x) m (reserve (Batch.fromArgs x)) left xs z) :
    x.f ≤ cursor z ∧ cursor z ≤ x.f + Capacity b ∧ (cursor z).size ≤ 27*scale b+1 ∧
    xs.length + left*x.cap ≤ x.reps*x.cap ∧
    xs.length < Capacity b ∧ (z.mem 117).toNat.size ≤ 23*scale b ∧
    (z.mem 119).toNat.size ≤ 4*scale b ∧
    AppendRoots.readback (Batch.fromArgs x).n z.mem = xs ∧
    x.f + (rowWords xs).length ≤ cursor z := by
  have len : xs.length ≤ x.slots := Nat.le_of_add_right_le r.room
  refine ⟨(Nat.le_add_right ..).trans r.low, r.upper.trans h.last_le,
    (Nat.size_le_size r.upper).trans h.last_bits, r.room, len.trans_lt h.slots_lt,
    ?_, ?_, r.control.read, ?_⟩
  · rw [r.control.stored, Int.toNat_natCast]
    exact (Nat.size_le_size len).trans h.slots_bits
  · rw [r.control.remaining, Int.toNat_natCast]
    exact (Nat.size_le_size r.count).trans h.count_bits
  · rw [ForestArgs.rowWords_length]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ len) _).trans r.low

#print axioms tree_list
#print axioms history
#print axioms list_bounds
#print axioms ready_bounds
end CVPRelease.VacantRate
