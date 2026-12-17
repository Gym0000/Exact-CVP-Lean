import ExactCVP.ReleaseGroupSliceCopy

/-! # Three paid gathers with a common resident stream -/

namespace CVPRelease.GroupSlice

open LinftySVP.Algorithm (Memory)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered.Main (Window)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (Log)
open Split (IntTable)
open DistinctRows (Materialized)

variable {W : Window} {s v u : Memory} {r g m j a k p c dst : ℕ} {B : Bases}
  {is : List (Fin r)} {X Y : IntTable r m} {D : IntTable r 2}

def bodyLog (B : Bases) (a : ℕ) (X Y : IntTable r m) (D : IntTable r 2)
    (is : List (Fin r)) : Log :=
  copyLog B.mid (B.sorted+a) B.outW X is ++
    (copyLog B.delta (B.sorted+a) B.outZ Y is ++ copyLog B.pairs (B.sorted+a) B.outIDs D is)

structure Ready (B : Bases) (r g m a k : ℕ) (s v : Memory) : Prop where
  keep : Preserved B r g m k s v
  loaded : Loaded B a k v

theorem Ready.next (h : Ready B r g m a k s v) (l : Layout W B r g m c) (room : k ≤ c)
    (fr : SameOutside (bodyWrites B k m) v u) : Ready B r g m a k s u :=
  ⟨preserved l room (h.keep.frame.trans (fr.mono Finset.subset_union_right)), h.loaded.keep l fr⟩

/-- Materialized lists at a common count in 22. This contract allows
equal rows or even equal pairs at different ranks. -/
structure Copied (B : Bases) (X Y : IntTable r m) (D : IntTable r 2)
    (is : List (Fin r)) (v : Memory) : Prop where
  mid : Materialized v B.outW (is.map X)
  delta : Materialized v B.outZ (is.map Y)
  pairs : Materialized v B.outIDs (is.map D)

theorem Copied.count (h : Copied B X Y D is v) : v 22 = (is.length : ℤ) := by
  simpa using h.pairs.count

theorem keep_map {e q : ℕ} {T : IntTable r p}
    (mat : Materialized s dst (is.map T)) (hi : 256 < dst) (lo : 256 < q)
    (room : is.length ≤ c) (free : Disjoint (rg dst (c*p)) (rg q (c*e)))
    (fr : SameOutside (copyWrites q is.length e) s v) :
    Materialized v dst (is.map T) := by
  apply keep_copy mat hi lo _ fr
  rw [List.length_map]
  exact free.mono (rg_mono (Nat.mul_le_mul_right _ room)) (rg_mono (Nat.mul_le_mul_right _ room))

theorem body_exact (l : Layout W B r g m c) (room : is.length ≤ c) (args : Args B r m j s)
    (data : Tables B X Y D s) (h : Slice B g j a is s) (fit : Fits (W.env 0).width X Y D)
    (start : Ready B r g m a is.length s v) :
    ∃ z, Trace W body v z (bodyTicks is.length m) (bodyWrites B is.length m)
        (bodyLog B a X Y D is) ∧ Copied B X Y D is z := by
  have reg := start.keep.fixed
  obtain ⟨t, w, mid⟩ := copy_exact 229 231 210 (by decide) (by decide) (by decide)
    (l.gatherW room h.bound) l.sorted.count h.positive
    ((reg _ (by decide) (by decide) (by decide) (by decide)).trans args.mid)
    ((reg _ (by decide) (by decide) (by decide) (by decide)).trans args.outW)
    ((reg _ (by decide) (by decide) (by decide) (by decide)).trans args.dim)
    start.loaded.stream start.loaded.count (start.keep.tables data).mid
    (start.keep.slice h).stream fit.mid
  have sw : copyWrites B.outW is.length m ⊆ bodyWrites B is.length m :=
    copy_sub Finset.subset_union_left
  have beforeZ := start.next l room (w.frame.mono sw)
  have rz := beforeZ.keep.fixed
  obtain ⟨y, z, delta⟩ := copy_exact 230 232 210 (by decide) (by decide) (by decide)
    (l.gatherZ room h.bound) l.sorted.count h.positive
    ((rz _ (by decide) (by decide) (by decide) (by decide)).trans args.delta)
    ((rz _ (by decide) (by decide) (by decide) (by decide)).trans args.outZ)
    ((rz _ (by decide) (by decide) (by decide) (by decide)).trans args.dim)
    beforeZ.loaded.stream beforeZ.loaded.count (beforeZ.keep.tables data).delta
    (beforeZ.keep.slice h).stream fit.delta
  have sz : copyWrites B.outZ is.length m ⊆ bodyWrites B is.length m :=
    copy_sub (Finset.subset_union_left.trans Finset.subset_union_right)
  have beforeIDs := beforeZ.next l room (z.frame.mono sz)
  have ri := beforeIDs.keep.fixed
  obtain ⟨out, ids, pairs⟩ := copy_exact 224 233 215 (by decide) (by decide) (by decide)
    (l.gatherIDs room h.bound) l.sorted.count h.positive
    ((ri _ (by decide) (by decide) (by decide) (by decide)).trans args.pairs)
    ((ri _ (by decide) (by decide) (by decide) (by decide)).trans args.outIDs)
    beforeIDs.loaded.stride beforeIDs.loaded.stream beforeIDs.loaded.count
    (beforeIDs.keep.tables data).pairs (beforeIDs.keep.slice h).stream fit.pairs
  have si : copyWrites B.outIDs is.length 2 ⊆ bodyWrites B is.length m :=
    copy_sub (Finset.subset_union_right.trans Finset.subset_union_right)
  have mid' := keep_map mid l.outW.high l.outZ.high room l.wz z.frame
  exact ⟨out, (w.enlarge sw).seq ((z.enlarge sz).seq (ids.enlarge si)),
    keep_map mid' l.outW.high l.outIDs.high room l.wi ids.frame,
    keep_map delta l.outZ.high l.outIDs.high room l.zi ids.frame, pairs⟩

theorem Copied.restore (done : Copied B X Y D is s) (l : Layout W B r g m c)
    (fr : SameOutside {23,204} s v) : Copied B X Y D is v := by
  have keep {d e : ℕ} {xs : List (Fin e → ℤ)} (hi : 256 < d) (mat : Materialized s d xs) :
      Materialized v d xs := by
    refine ⟨(fr _ (by decide)).trans mat.count, fun i j => (fr _ ?_).trans (mat.table i j)⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  exact ⟨keep l.outW.high done.mid, keep l.outZ.high done.delta, keep l.outIDs.high done.pairs⟩

#print axioms body
#print axioms body_exact
#print axioms Copied.restore

end CVPRelease.GroupSlice
