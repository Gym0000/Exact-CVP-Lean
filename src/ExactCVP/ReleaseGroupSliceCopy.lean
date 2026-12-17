import ExactCVP.ReleaseGroupSliceLayout

/-! # Instruction-by-instruction indirect access certificates -/

namespace CVPRelease.GroupSlice

open LinftySVP.Algorithm (Memory)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun Observed Log)
open Chunks (blockLog indirect)
open Split (IntTable)
open DistinctRows (gatherLog Materialized)

variable {W : Window} {s v u : Memory} {r g m j a k p c src dst ptr : ℕ} {B : Bases}
  {is : List (Fin r)} {X : IntTable r p}

/-- Simultaneous execution and observation in the same arbitrary caller. -/
structure Trace (W : Window) (t : Text) (s v : Memory) (k : ℕ) (E : Finset ℕ) (log : Log) : Prop
    extends ExactRun W t s v k E where
  accesses : Observed t s log
  length : log.length = k

variable {t b : Text} {E F : Finset ℕ} {l q : Log}

theorem Trace.enlarge (path : Trace W t s v k E l) (sub : E ⊆ F) :
    Trace W t s v k F l :=
  ⟨path.toExactRun.enlarge sub, path.accesses, path.length⟩

theorem Trace.seq (first : Trace W t s v k E l) (second : Trace W b v u p E q) :
    Trace W (.seq t b) s u (k+p) E (l++q) :=
  ⟨first.toExactRun.seq second.toExactRun,
   first.accesses.seq first.toExactRun first.length second.accesses,
   by rw [List.length_append, first.length, second.length]⟩

def headerLog (d j a k : ℕ) : Log :=
  [none, none, none, some (.read (d+2*j) (a : ℤ)), none,
    some (.read (d+2*j+1) (k : ℤ)), none, none, none]

theorem header_accesses (lay : Layout W B r g m c) (args : Args B r m j s)
    (h : Slice B g j a is s) : Observed header s (headerLog B.desc j a is.length) := by
  obtain ⟨u, path, ptr, one⟩ := index_exact lay.desc h.index args.desc args.index
  have first : Observed (block indexOps) s [none,none,none] :=
    Observed.ops _ (by simp [indexOps, Named.Op.lower]) rfl
  have lo := lay.desc.high
  have keep (p : ℕ) (hp : 256 < p) : u p = s p :=
    path.frame p (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
  have start := (keep _ (by omega : 256 < B.desc+2*j)).trans h.start
  have count := (keep _ (by omega : 256 < B.desc+2*j+1)).trans h.count
  have eff : (u 215).toNat = B.desc+2*j := by rw [ptr, Int.toNat_natCast]
  have next : (u 215 + u 23).toNat = B.desc+2*j+1 := by rw [ptr, one]; omega
  have ne (i : ℕ) (hi : i ≤ 256) : B.desc+2*j+1 ≠ i := by omega
  have last : Observed (block readOps) u
      [some (.read (B.desc+2*j) (a : ℤ)), none, some (.read (B.desc+2*j+1) (is.length : ℤ)),
        none, none, none] := by
    apply Observed.ops _ (by simp [readOps, Named.Op.lower])
    simp [readOps, blockLog, Named.Op.lower, instruction, eval, indirect,
      Finsupp.update_apply, eff, next, ne, start, count]
  exact first.seq path rfl last

/-- A gather reads the very same stream on all three passes. There is
one ID lookup per row even for zero-dimensional coordinate tables. -/
def copyLog (src ptr dst : ℕ) (X : IntTable r p) (is : List (Fin r)) : Log :=
  [none, none, none, none] ++ gatherLog src ptr dst X is

theorem copy_exact (x y z : Fin 256) (hx : 220 ≤ x.val) (hy : 220 ≤ y.val)
    (hz : z.val = 210 ∨ z.val = 215)
    (lay : DistinctRows.GatherLayout W src ptr dst r is.length p)
    (rows : r ≤ W.hi) (positive : 0 < is.length)
    (source : s x.val = (src : ℤ)) (dest : s y.val = (dst : ℤ))
    (dim : s z.val = (p : ℤ)) (stream : s 204 = (ptr : ℤ)) (count : s 22 = (is.length : ℤ))
    (table : Edge.TableAt s src X) (words : WordsAt s ptr (Radix.encode is))
    (fit : Edge.FitsTable (W.env 0).width X) :
    ∃ v, Trace W (copy x y z) s v (copyTicks is.length p) (copyWrites dst is.length p)
        (copyLog src ptr dst X is) ∧ Materialized v dst (is.map X) := by
  have hs := lay.source.bound
  have hd := lay.dest.bound
  have hp := (Nat.le_mul_of_pos_left p positive).trans lay.dest.count
  obtain ⟨u, first, base, out, stride⟩ := bind_exact x y z hx hy hz lay.stream.room
    (by omega : src ≤ W.hi) (by omega : dst ≤ W.hi) hp source dest dim
  have high := lay.source.high
  have ids := lay.stream.high
  have keep (i : ℕ) (hi : 256 < i) : u i = s i :=
    first.frame i (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
  have input : DistinctRows.GatherInput src ptr dst X is u :=
    ⟨⟨base, stride, (first.frame _ (by decide)).trans stream,
       (first.frame _ (by decide)).trans count, out⟩,
     fun i j => (keep _ (by omega)).trans (table i j),
     fun i => (keep _ (by omega)).trans (Radix.ids_iff.mpr words i.val i.isLt)⟩
  obtain ⟨v, path, _, mat⟩ := DistinctRows.gather_exact lay input rows fit
  have init : Trace W (block (bindOps x y z)) s u 4 copyRegs [none,none,none,none] :=
    ⟨first.enlarge (by decide), Observed.ops _ (by simp [bindOps, Named.Op.lower]) rfl, rfl⟩
  have sub : DistinctRows.gatherWrites dst is.length p ⊆ copyWrites dst is.length p :=
    Finset.union_subset_union Finset.subset_union_right (Finset.Subset.refl _)
  have last : Trace W DistinctRows.gather u v (DistinctRows.gatherTicks is.length p)
      (copyWrites dst is.length p) (gatherLog src ptr dst X is) :=
    ⟨path.enlarge sub, DistinctRows.gather_accesses lay input rows fit,
      DistinctRows.gatherLog_length ..⟩
  exact ⟨v, (init.enlarge Finset.subset_union_left).seq last, mat⟩

#print axioms headerLog
#print axioms header_accesses
#print axioms copyLog
#print axioms copy_exact

end CVPRelease.GroupSlice
