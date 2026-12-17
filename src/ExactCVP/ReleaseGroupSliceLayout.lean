import ExactCVP.ReleaseGroupSliceHeader

/-! # Read-only aliases, destination capacities and prefix frames -/

namespace CVPRelease.GroupSlice

open LinftySVP.Algorithm (Memory)
open LinftySVP.Algorithm.Structured (SameOutside)
open LinftySVP.Layered.Main (Window)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open StableLast (Area)
open Split (IntTable)

variable {W : Window} {s v : Memory} {r g m j a k p c i src dst : ℕ} {B : Bases}
  {X Y : IntTable r m} {D : IntTable r 2} {is : List (Fin r)}

theorem mem_headRegs : i ∈ headRegs ↔ i = 22 ∨ i = 23 ∨ i = 204 ∨ i = 214 ∨
    i = 215 ∨ i = 216 := by
  simp only [headRegs, Finset.mem_insert, Finset.mem_singleton]

theorem mem_copyRegs : i ∈ copyRegs ↔ i = 20 ∨ i = 21 ∨ (23 ≤ i ∧ i < 28) ∨
    (217 ≤ i ∧ i ≤ 219) ∨ i = 256 := by
  simp only [copyRegs, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    DistinctRows.mem_gatherRegs]
  omega

theorem mem_writes : i ∈ writes B k m ↔
    (20 ≤ i ∧ i < 28) ∨ i = 204 ∨ (214 ≤ i ∧ i ≤ 219) ∨ i = 256 ∨ i ∈ outputs B k m := by
  simp only [writes, bodyWrites, Finset.mem_union, mem_copyRegs, mem_headRegs]
  by_cases h : i ∈ outputs B k m <;> simp only [h, or_true, or_false, iff_self]
  omega

theorem outputs_mono (h : k ≤ c) : outputs B k m ⊆ outputs B c m :=
  Finset.union_subset_union (rg_mono (Nat.mul_le_mul_right m h))
    (Finset.union_subset_union (rg_mono (Nat.mul_le_mul_right m h))
      (rg_mono (Nat.mul_le_mul_right 2 h)))

theorem Layout.high (l : Layout W B r g m c) (h : i ∈ sources B r g m) : 256 < i := by
  have := l.mid.high
  have := l.delta.high
  have := l.pairs.high
  have := l.sorted.high
  have := l.desc.high
  simp only [sources, Finset.mem_union, mem_rg] at h
  omega

theorem Layout.outHigh (l : Layout W B r g m c) (h : i ∈ outputs B k m) : 256 < i := by
  have := l.outW.high
  have := l.outZ.high
  have := l.outIDs.high
  simp only [outputs, Finset.mem_union, mem_rg] at h
  omega

theorem Layout.gather (l : Layout W B r g m c) (room : k ≤ c) (bound : a+k ≤ r)
    (input : Area W src (r*p)) (dest : Area W dst (c*p))
    (sub : rg src (r*p) ⊆ sources B r g m) (out : rg dst (c*p) ⊆ outputs B c m) :
    DistinctRows.GatherLayout W src (B.sorted+a) dst r k p := by
  have hi := l.sorted.bound
  have hd := dest.bound
  have le := Nat.mul_le_mul_right p room
  have free := l.free.mono_right ((rg_mono le).trans out)
  have sorted : rg B.sorted r ⊆ sources B r g m :=
    Finset.subset_union_right.trans Finset.subset_union_left
  have small : rg (B.sorted+a) k ⊆ rg B.sorted r :=
    rg_subset (by omega) (by omega)
  exact ⟨input, ⟨l.sorted.high.trans_le (Nat.le_add_right ..), by omega⟩,
    ⟨dest.high, by omega⟩, free.mono_left sub, free.mono_left (small.trans sorted)⟩

theorem Layout.gatherW (l : Layout W B r g m c) (room : k ≤ c) (bound : a+k ≤ r) :
    DistinctRows.GatherLayout W B.mid (B.sorted+a) B.outW r k m :=
  l.gather room bound l.mid l.outW
    (Finset.subset_union_left.trans (Finset.subset_union_left.trans
      (Finset.subset_union_left.trans Finset.subset_union_left))) Finset.subset_union_left

theorem Layout.gatherZ (l : Layout W B r g m c) (room : k ≤ c) (bound : a+k ≤ r) :
    DistinctRows.GatherLayout W B.delta (B.sorted+a) B.outZ r k m :=
  l.gather room bound l.delta l.outZ
    (Finset.subset_union_right.trans (Finset.subset_union_left.trans
      (Finset.subset_union_left.trans Finset.subset_union_left)))
    (Finset.subset_union_left.trans Finset.subset_union_right)

theorem Layout.gatherIDs (l : Layout W B r g m c) (room : k ≤ c) (bound : a+k ≤ r) :
    DistinctRows.GatherLayout W B.pairs (B.sorted+a) B.outIDs r k 2 :=
  l.gather room bound l.pairs l.outIDs
    (Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left))
    (Finset.subset_union_right.trans Finset.subset_union_right)

/-- At every prefix, even unused cells within the caller's allocation
remain equal to their entry values. Only 204 is borrowed among arguments. -/
structure Preserved (B : Bases) (r g m k : ℕ) (s v : Memory) : Prop where
  frame : SameOutside (writes B k m) s v
  inputs : ∀ i ∈ sources B r g m, v i = s i
  fixed : ∀ i, 200 ≤ i → i < 256 → i ≠ 204 → (i < 214 ∨ 219 < i) → v i = s i
  caller : ∀ i, 256 < i → i ∉ outputs B k m → v i = s i

theorem preserved (l : Layout W B r g m c) (room : k ≤ c) (fr : SameOutside (writes B k m) s v) :
    Preserved B r g m k s v := by
  have caller (i : ℕ) (hi : 256 < i) (outside : i ∉ outputs B k m) : v i = s i :=
    fr _ (by simp only [mem_writes, outside, or_false]; omega)
  refine ⟨fr, fun i h => caller i (l.high h)
    (Finset.disjoint_left.mp (l.free.mono_right (outputs_mono room)) h), ?_, caller⟩
  intro i lo hi ne h
  have miss : i ∉ outputs B k m := fun e => (l.outHigh e).not_ge hi.le
  exact fr _ (by simp only [mem_writes, miss, or_false]; omega)

theorem Preserved.args (h : Preserved B r g m k s v) (args : Args B r m j s)
    (base : v 204 = (B.desc : ℤ)) : Args B r m j v := by
  refine ⟨?_, base, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    refine (h.fixed _ (by decide) (by decide) (by decide) (by decide)).trans ?_
  · exact args.sorted
  · exact args.index
  · exact args.dim
  · exact args.rows
  · exact args.pairs
  · exact args.mid
  · exact args.delta
  · exact args.outW
  · exact args.outZ
  · exact args.outIDs

theorem Preserved.tables (h : Preserved B r g m k s v) (data : Tables B X Y D s) :
    Tables B X Y D v := by
  refine ⟨fun i j => (h.inputs _ ?_).trans (data.mid i j),
    fun i j => (h.inputs _ ?_).trans (data.delta i j),
    fun i j => (h.inputs _ ?_).trans (data.pairs i j)⟩
  · simp only [sources, Finset.mem_union]
    exact .inl (.inl (.inl (.inl (Edge.row_mem _ i j))))
  · simp only [sources, Finset.mem_union]
    exact .inl (.inl (.inl (.inr (Edge.row_mem _ i j))))
  · simp only [sources, Finset.mem_union]
    exact .inl (.inl (.inr (Edge.row_mem _ i j)))

theorem Preserved.slice (h : Preserved B r g m k s v) (data : Slice B g j a is s) :
    Slice B g j a is v := by
  have hj := data.index
  have bound := data.bound
  have read (i : ℕ) (hi : i ∈ rg B.desc (2*g)) := h.inputs _ (Finset.mem_union_right _ hi)
  refine ⟨hj, data.positive, bound, (read _ (mem_rg.mpr (by omega))).trans data.start,
    (read _ (mem_rg.mpr (by omega))).trans data.count, Radix.ids_iff.mp ?_⟩
  intro i hi
  exact (h.inputs _ (Finset.mem_union_left _ (Finset.mem_union_right _
    (mem_rg.mpr (by omega))))).trans (Radix.ids_iff.mpr data.stream i hi)

theorem Loaded.keep (h : Loaded B a k s) (l : Layout W B r g m c)
    (fr : SameOutside (bodyWrites B k m) s v) : Loaded B a k v := by
  have eq (i : ℕ) (hi : i = 22 ∨ 200 ≤ i ∧ i ≤ 216) : v i = s i := by
    have miss : i ∉ outputs B k m := fun e => (l.outHigh e).not_ge (by omega)
    exact fr _ (by simp only [bodyWrites, Finset.mem_union, mem_copyRegs, miss, or_false]; omega)
  exact ⟨(eq _ (by decide)).trans h.stream, (eq _ (by decide)).trans h.count,
    (eq _ (by decide)).trans h.saved, (eq _ (by decide)).trans h.stride,
    (eq _ (by decide)).trans h.start⟩

theorem copy_sub (out : rg dst (k*p) ⊆ outputs B k m) :
    copyWrites dst k p ⊆ bodyWrites B k m :=
  Finset.union_subset_union (Finset.Subset.refl _) out

/-- Retain a completed rectangular destination through another pass. -/
theorem keep_copy {q e : ℕ} {xs : List (Fin p → ℤ)}
    (mat : DistinctRows.Materialized s dst xs) (hi : 256 < dst) (lo : 256 < q)
    (free : Disjoint (rg dst (xs.length*p)) (rg q (k*e)))
    (fr : SameOutside (copyWrites q k e) s v) : DistinctRows.Materialized v dst xs := by
  refine ⟨(fr _ (by rw [copyWrites, Finset.mem_union, mem_copyRegs, mem_rg]; omega)).trans
    mat.count, ?_⟩
  intro i j
  have miss := Finset.disjoint_left.mp free (Edge.row_mem dst i j)
  rw [mem_rg] at miss
  exact (fr _ (by rw [copyWrites, Finset.mem_union, mem_copyRegs, mem_rg]; omega)).trans
    (mat.table i j)

#print axioms preserved
#print axioms Preserved.slice
#print axioms Layout.gather
#print axioms keep_copy

end CVPRelease.GroupSlice
