import ExactCVP.ReleaseTabSelectCost

/-! Self-sizing deduplication of untagged raw roots. The width pass uses
the signed scan directly, without any dummy pair table. -/

namespace CVPRelease.TabSelect

open LinftySVP.Algorithm (Memory Program State run addressBits bits bits_mul_bound)
open LinftySVP.Algorithm.Structured (SameOutside At fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Split (IntTable)
open Edge (Fits FitsTable TableAt RowAt)
open TableRows (distinct select score margin)

def scratch (B : Buffers) (u n : ℕ) :=
  DistinctRows.workspace B.rows u ∪ rg B.rows.dest (u*n)

/-- In addition to the two consumer layouts, the prepass must keep X and
y intact. No condition is placed on the contents of any writable area. -/
structure Allocation (W : Window) (B : Buffers) (p n u : ℕ) : Prop extends Layout W B p n u where
  dedup : DistinctRows.Layout W B.rows u n n
  matrixFree : Disjoint (rg B.matrix (p*n)) (scratch B u n)
  targetFree : Disjoint (rg B.target p) (scratch B u n)

/-- The complete entry descriptor. Cell 213 is scratch. -/
structure Args (B : Buffers) (c : Scalars) (p n u : ℕ) (s : Memory) : Prop where
  extra : Extra B c p s
  source : s 210 = (B.rows.source : ℤ)
  raw : s 211 = (u : ℤ)
  stride : s 212 = (n : ℤ)
  keys : s 214 = (B.rows.keys : ℤ)
  marks : s 215 = (B.rows.marks : ℤ)
  ids : s 216 = (B.rows.ids : ℤ)
  dense : s 217 = (B.rows.dest : ℤ)

variable {p n : ℕ}

structure Input (B : Buffers) (c : Scalars) (X : IntTable p n) (y : Fin p → ℤ)
    (xs : List (Coeff n)) (s : Memory) : Prop where
  args : Args B c p n xs.length s
  matrix : TableAt s B.matrix X
  target : RowAt s B.target y
  rows : TableAt s B.rows.source xs.get

/-- The physical boundary at PC offset 285. The position table indexes
the last occurrences of the original list. -/
structure Deduped (B : Buffers) (c : Scalars) (X : IntTable p n) (y : Fin p → ℤ)
    (xs : List (Coeff n)) (s : Memory) : Prop where
  resident : Resident B c X y xs s
  measured : s 213 = (DedupPayload.dataWidth xs.get : ℤ)
  last : StableLast.Indexes s B.rows.ids xs.get (· ≠ ·) (distinct xs)

def dedupTicks (u n b k : ℕ) :=
  DedupPayload.widthTicks u n b + DistinctRows.ticksFor u n b k

def dedupWrites (B : Buffers) (u n k : ℕ) :=
  DedupPayload.widthWrites ∪ DistinctRows.writes B.rows u k n

variable {W : Window} {B : Buffers} {c : Scalars} {u w k : ℕ}
  {s v : Memory} {X : IntTable p n} {y : Fin p → ℤ} {xs : List (Coeff n)}

theorem measure_run (l : Allocation W B p n xs.length) (h : Input B c X y xs s)
    (fit : Bounds c X y xs w) (wide : width p n xs.length w ≤ W.width) :
    Runs W DedupPayload.widthText s
      (DedupPayload.widthTicks xs.length n (DedupPayload.dataWidth xs.get)) DedupPayload.widthWrites
      (DistinctRows.Input B.rows (DedupPayload.dataWidth xs.get) xs.get) := by
  have a := h.args
  have area := l.dedup.payload.area
  have bound : DedupPayload.dataWidth xs.get ≤ w :=
    DedupPayload.dataWidth_le_iff.mpr fit.rows
  have space : n.size + w + 2 ≤ (W.env 0).width := by
    rw [width_eq] at wide
    simp only [Window.env]
    omega
  obtain ⟨z, path, value, unit⟩ := DedupPayload.scan_exact area l.dedup.sort.pack.count
    (by omega) (by omega) a.source a.raw a.stride h.rows fit.rows
  have len : (DedupPayload.peak (DedupPayload.flat xs.get) (xs.length*n)).size ≤
      (W.env 0).width := by rw [← DedupPayload.dataWidth_eq]; omega
  apply (path.runs (post := fun m => m 23 = 1 ∧
    m 20 = (DedupPayload.peak (DedupPayload.flat xs.get) (xs.length*n) : ℤ)) ⟨unit, value⟩).seq
  rintro m fr ⟨one, peak⟩
  have sizeRun := Setup.size_run area.room (by omega) len peak
  rw [← DedupPayload.dataWidth_eq] at sizeRun
  apply sizeRun.seq
  intro b pre size
  apply (DedupPayload.save_run area.room (by omega) ((pre _ (by decide)).trans one) size).result
  intro d saved exponent
  have frame : SameOutside DedupPayload.widthWrites s d := fr.union_trans (pre.union_trans saved)
  refine ⟨⟨⟨(frame _ (by decide)).trans a.source, (frame _ (by decide)).trans a.raw,
    (frame _ (by decide)).trans a.stride, exponent, (frame _ (by decide)).trans a.keys⟩,
    (frame _ (by decide)).trans a.marks, (frame _ (by decide)).trans a.ids,
    (frame _ (by decide)).trans a.dense⟩, ?_⟩
  intro i j
  have high := area.high
  exact (frame _ (by rw [DedupPayload.mem_widthWrites]; omega)).trans (h.rows i j)

theorem input_preserved (len : k ≤ u)
    (fr : SameOutside (dedupWrites B u n k) s v) {a : ℕ}
    (hi : 256 < a) (free : a ∉ scratch B u n) : v a = s a := by
  simp only [scratch, Finset.mem_union, not_or] at free
  have tail : a ∉ rg B.rows.dest (k*n) :=
    fun h => free.2 (rg_mono (Nat.mul_le_mul_right n len) h)
  apply fr
  rw [dedupWrites, Finset.mem_union, DedupPayload.mem_widthWrites, DistinctRows.mem_writes]
  simp only [free.1, tail, or_false]
  omega

theorem handoff (l : Allocation W B p n xs.length) (h : Input B c X y xs s)
    (fr : SameOutside (dedupWrites B xs.length n (distinct xs).length) s v)
    (mat : DistinctRows.Materialized v B.rows.dest (distinct xs)) :
    Resident B c X y xs v := by
  have keep (i : ℕ) (lo : 210 ≤ i) (up : i ≤ 212 ∨ i = 217 ∨ 230 ≤ i ∧ i ≤ 239) :
      v i = s i := by
    have high := l.dedup.dest.high
    have miss : i ∉ DistinctRows.workspace B.rows xs.length :=
      fun mem => (l.dedup.high mem).not_ge (by omega)
    apply fr
    rw [dedupWrites, Finset.mem_union, DedupPayload.mem_widthWrites,
      DistinctRows.mem_writes, mem_rg]
    simp only [miss, false_or]
    omega
  refine ⟨⟨h.args.extra.keep (fun _ lo up => keep _ (by omega) (by omega)),
    (keep _ (by decide) (by decide)).trans h.args.raw,
    (keep _ (by decide) (by decide)).trans h.args.stride,
    (keep _ (by decide) (by decide)).trans h.args.dense, mat.count⟩, ?_, ?_, mat.table⟩
  · intro i j
    have := l.scoring.xHigh
    exact (input_preserved (distinct_le xs) fr (by omega)
      (Finset.disjoint_left.mp l.matrixFree (Edge.row_mem B.matrix i j))).trans (h.matrix i j)
  · intro i
    have := l.scoring.vHigh
    have cell : B.target+i.val ∈ rg B.target p := mem_rg.mpr (by omega)
    exact (input_preserved (distinct_le xs) fr (by omega)
      (Finset.disjoint_left.mp l.targetFree cell)).trans (h.target i)

theorem dedup_run (l : Allocation W B p n xs.length) (h : Input B c X y xs s)
    (fit : Bounds c X y xs w) (wide : width p n xs.length w ≤ W.width) :
    Runs W dedupText s
      (dedupTicks xs.length n (DedupPayload.dataWidth xs.get) (distinct xs).length)
      (dedupWrites B xs.length n (distinct xs).length) (Deduped B c X y xs) := by
  have ok := DedupPayload.dataWidth_fits xs.get
  have hw := pack_wide wide (DedupPayload.dataWidth_le_iff.mpr fit.rows)
  have order : (DistinctRows.chosen (DedupPayload.dataWidth xs.get) xs.get).map xs.get =
      distinct xs := by simpa using DistinctRows.chosen_order ok
  have len := congrArg List.length order
  rw [List.length_map] at len
  apply (measure_run l h fit wide).seq
  intro m fr ready
  have run := DistinctRows.distinctRows_run_precise l.dedup ready ok hw
  rw [len] at run
  apply run.result
  intro z post result
  have measured := (result.saved.descriptors 213 (by decide) (by decide)).trans
    ready.args.pack.exponent
  exact ⟨handoff l h (fr.union_trans post) (by simpa using result.rows), measured,
    by simpa using result.indexes⟩

#print axioms dedupTicks
#print axioms measure_run
#print axioms handoff
#print axioms dedup_run

end CVPRelease.TabSelect
