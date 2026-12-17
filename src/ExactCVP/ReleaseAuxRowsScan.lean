import ExactCVP.ReleaseAuxRowsBlocks

/-! # Normalized descending rows and the actual exit cursor -/

namespace CVPRelease.AuxRows

open LinftySVP.Algorithm (Memory State Program bits addressBits run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber (Maps)
open EndLeaf (Request)
open GramRebase (Represents cache)
open ShearRAM (rowLen batchText batchTicks batchWrites)

section Batch
open ShearRAM (BatchLayout BatchInput BatchInv Fits atRow width bank_sub control
  batch_init batch_round thenRun batchBody coreTicks)

variable {n k w : ℕ} {W : Window} {p : ShearRAM.Pointers} {C : LevelReuse.Cache n}
  {T : ZM n n} {hk : k ≤ n} {u : Memory}

/-- Retain the final invariant of the existing batch text, including
the pointer advanced by the last store. For an empty cut the pointer
comes directly from batch initialization. -/
theorem batch_cursor (b : BatchLayout W p n k) (wide : width n w ≤ W.width)
    (fits : ∀ i, Fits (atRow C T hk i) w) (data : BatchInput p C T hk u) :
    Runs W batchText u (batchTicks n w k) (batchWrites p.dst n k)
      (BatchInv p C T hk 0) := by
  unfold batchText batchTicks
  refine thenRun (batch_init b data) (bank_sub le_rfl) ?_
  intro v _ init
  have top := b.targets.top
  have ctrl : ctl ∈ batchWrites p.dst n k := by
    rw [batchWrites, ShearRAM.mem_footprint]
    exact .inl (.inr rfl)
  have loop := Runs.countdown (r := r[80]) (body := batchBody) (ticks := 6+(coreTicks n w+1))
    (I := BatchInv p C T hk) (E := batchWrites p.dst n k) b.room ctrl
    (by omega) init (fun _ _ h => h.count) (fun _ _ h => h.transfer b)
    (fun i _ hi h => batch_round b wide ⟨i,hi⟩ (fits _) h)
  exact loop

end Batch

variable {d r m c j src F : ℕ} {D : ℤ} {X : GramCore.Data m (15*d+r)}
  {y : GramCore.Column m} {q : Request d r m c} {C : LevelReuse.Cache (15*d+r)}
  {u v : Memory} {P : Program} {s z : State}

structure Scanned (C : LevelReuse.Cache (15*d+r)) (q : Request d r m c)
    (src F : ℕ) (v : Memory) : Prop where
  data : CacheLeaf.RowsInput C q (ptr (15*d+r) c src F) v
  rows : WordsAt v (dst (15*d+r) F) q.base.leaf.problem.rows
  stop : v 81 = (next (15*d+r) c F : ℤ)
  zero : v 83 = 0

/-- The common scale cancels against each scaled diagonal. Use the
width of just the selected integers and the reader level. -/
theorem scan (rep : Represents X y D q.A q.t) (full : LinearIndependent ℚ q.A.col)
    (packed : Packed (cache D X y) q.hk src F v)
    (data : CacheLeaf.RowsInput (cache D X y) q (ptr (15*d+r) c src F) u) :
    let n := 15*d+r
    let w := CacheLeaf.shearBits (cache D X y) q
    Runs (window n c q.J F w) batchText u (batchTicks n w c)
      (batchWrites (dst n F) n c) (Scanned (cache D X y) q src F) := by
  intro n w
  have layout := packed.layout (J := q.J) (w := w)
  apply (batch_cursor layout (Nat.le_add_left ..) (CacheLeaf.fits rep full) data).result
  intro z _ h
  refine ⟨h.data, ?_, h.ptr, h.zero⟩
  rw [← (CacheLeaf.arrays rep full).1]
  exact (ShearRAM.table_iff (p := ptr n c src F)).mpr (fun i => h.done i (Nat.zero_le _))

/-- The retained square and rational chart are both usable by the caller.
The two pointers delimit precisely the normalized output. -/
structure Output (q : Request d r m c) (F : ℕ) (v : Memory) : Prop where
  base : v 155 = (dst (15*d+r) F : ℤ)
  free : v 113 = (next (15*d+r) c F : ℤ)
  matrix : WordsAt v F (zm (Shear.T q.M q.J))
  rows : WordsAt v (dst (15*d+r) F) q.base.leaf.problem.rows

theorem finish {w : ℕ} (high : 257 < F) (h : Scanned C q src F u) :
    Runs (window (15*d+r) c q.J F w) (block publishOps) u 2 publishWrites (Output q F) := by
  have hi : 257 < dst (15*d+r) F := by unfold dst; omega
  have room : 256 < next (15*d+r) c F := by unfold next; omega
  apply (publish (W := window (15*d+r) c q.J F w) room le_rfl h.data.dest h.stop h.zero).result
  intro z fr ports
  refine ⟨ports.1, ports.2, fun i => (fr _ ?_).trans (h.data.matrix i),
    fun i => (fr _ ?_).trans (h.rows i)⟩
  all_goals
    simp only [publishWrites, Finset.mem_insert, Finset.mem_singleton]
    omega

/-- A single packed input assertion for the two adjacent arrays. -/
def integers {n : ℕ} (C : LevelReuse.Cache n) (hk : c ≤ n) : List ℤ :=
  zm (ShearRAM.cacheLines C hk) ++ vw (ShearRAM.cacheTargets C hk)

theorem integers_length {n : ℕ} (B : LevelReuse.Cache n) (hk : c ≤ n) :
    (integers B hk).length = c*n+c := by
  rw [integers, List.length_append, ShearRAM.matrix_length, vw, List.length_ofFn]

theorem packed_iff {n : ℕ} {B : LevelReuse.Cache n} {hk : c ≤ n} :
    Packed B hk src F u ↔ 257 < src ∧ src+c*n+c ≤ F ∧ WordsAt u src (integers B hk) := by
  rw [integers, ReverseRAM.array_append, ShearRAM.matrix_length]
  exact ⟨fun h => ⟨h.high,h.room,h.lines,h.targets⟩,
    fun ⟨a,b,l,t⟩ => ⟨a,b,l,t⟩⟩

theorem Output.row (out : Output q F v) (i : Fin c) :
    let n := 15*d+r
    let x := q.base.leaf.problem
    WordsAt v (dst n F + (c-(i.val+1))*rowLen n)
      (CenterRAM.rowWords (CVPBase.gsCoordinate x.matrix (i.castLE q.hk) q.t)
        (CenterBits.laterRow (i.castLE q.hk) (CVPBase.gsCoeff x.matrix (i.castLE q.hk)))) := by
  intro n x
  have all := (ShearRAM.words_rows (m := v) (a := dst n F)
    (fun i : Fin c => x.rowWords i.rev) (stride := rowLen n)
    (fun i => x.row_length i.rev)).mp out.rows
  have row := all i.rev
  rw [Fin.rev_rev, Fin.val_rev, x.row_eq] at row
  exact row

#print axioms batch_cursor
#print axioms scan
#print axioms finish
#print axioms integers
#print axioms packed_iff
#print axioms Output.row

end CVPRelease.AuxRows
