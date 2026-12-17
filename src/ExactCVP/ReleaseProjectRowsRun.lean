import ExactCVP.ReleaseProjectRowsBlocks

/-! # Exact execution from the flag header and the original packed array -/

namespace CVPRelease.ProjectRows

open LinftySVP.Algorithm (Memory State Program bits addressBits run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open FlagLayout (Bases Layout Header)
open GramCore (Data Column)
open GramRebase (projected scale)
open Edge (ExactRun)
open CVP.Parameters (Schedule)

variable {a : Bases} {c : Schedule} {L m n k w : ℕ} {D : ℤ}
    {X : Data m n} {y : Column m} {u v : Memory} {W : Window}

/-- The intermediate memories certify the two nested calls on the same path.
The original projected target is needed only up to the transpose. -/
structure Stages (W : Window) (a : Bases) (X : Data m n) (y : Column m)
    (D : ℤ) (k w : ℕ) (hn : n ≤ m) (v b d e f u : Memory) : Prop where
  setup : ExactRun W (block cutOps) v b 5 cutRegs
  input : CutGram.CutInput a.free a.cols X y k b
  cut : ExactRun W CutGram.cutText b d (CutGram.ticks m n k) (CutGram.writes a.free m n)
  computed : CutGram.Computed a.free a.cols w X y k d
  prepare : ExactRun W (block suffixOps) d e 4 suffixRegs
  slice : ColumnRAM.Source (source a m k) (suffix X y k) (trailer X y k hn) e
  product : e 235 = scale X y D k
  transpose : ExactRun W ColumnRAM.transposeText e f (ColumnRAM.transposeTicks (n-k) m)
    (ColumnRAM.transposeWrites (q a m n k) (words m (n-k)))
  cache : ColumnRAM.Cached (source a m k) (q a m n k) (suffix X y k) (trailer X y k hn) f
  publish : ExactRun W (block exportOps) f u 4 exportRegs
  result : Output a X y D k u

private theorem join {b : Memory} {t r : Text} {i j : ℕ} {E F : Finset ℕ}
    (first : ExactRun W t v b i E) (second : ExactRun W r b u j F) :
    ExactRun W (.seq t r) v u (i+j) (E ∪ F) :=
  (first.enlarge Finset.subset_union_left).seq (second.enlarge Finset.subset_union_right)

theorem Stages.path {b d e f : Memory} {hn : n ≤ m}
    (h : Stages W a X y D k w hn v b d e f u) :
    ExactRun W projectText v u (ticks m n k) (writes a m n k) :=
  join h.setup (join h.cut (join h.prepare (join h.transpose h.publish)))

theorem fits_suffix (mag : GramRAM.ScaleFits (GramActual.field m n w) (GramCore.run X y k))
    (hn : n ≤ m) :
    Edge.FitsTable (window a m n k w).width (suffix X y k) ∧
    Edge.Fits (window a m n k w).width (trailer X y k hn) := by
  have le : GramActual.field m n w ≤ (window a m n k w).width :=
    Nat.le_mul_of_pos_left _ (by decide : 0 < 3)
  exact ⟨fun j i => (mag.2.1 (Pick.offset k j) i).trans le,
    fun i => (mag.2.2 ⟨i.val, lt_of_lt_of_le i.isLt ((Nat.sub_le n k).trans hn)⟩).trans le⟩

/-- The old contents of every destination may be arbitrary. Cleanliness
will be used only to establish cleanliness of the returned frontier. -/
theorem stages (header : Header c L m n D a k v) (lay : Layout L m n a)
    (data : GramRAM.Packed v a.cols X y) (hk : k < n) (hn : n ≤ m)
    (ind : LinearIndependent ℚ (GramCore.basis X).col)
    (small : GramRAM.Small w X y) (denBits : bits D ≤ w) :
    ∃ b d e f u, Stages (window a m n k w) a X y D k w hn v b d e f u := by
  have gl := gram_layout lay hk hn w
  have tl := transpose_layout lay k w
  obtain ⟨b, setup, input⟩ := cut_setup gl header data hk.le
  obtain ⟨d, cut, done⟩ := CutGram.cut_exact gl input hk.le ind small le_rfl
  have hp := gl.pLow
  have den : d 243 = D :=
    (cut.frame _ (by rw [CutGram.mem_writes]; omega)).trans
      ((setup.frame _ (by decide)).trans header.den)
  have zero : d 255 = 0 :=
    (cut.frame _ (by rw [CutGram.mem_writes]; omega)).trans
      ((setup.frame _ (by decide)).trans header.zero)
  obtain ⟨e, prep, src, prod⟩ := suffix_setup gl hk.le hn done zero den denBits le_rfl
  obtain ⟨mat, tgt⟩ := fits_suffix (a := a) done.magnitude hn
  obtain ⟨f, copy, cache⟩ := ColumnRAM.transpose_trace tl src mat tgt
  have high := tl.high
  have zf : f 255 = 0 :=
    (copy.frame _ (by rw [ColumnRAM.mem_transpose]; omega)).trans
      ((prep.frame _ (by decide)).trans zero)
  have pf : f 235 = scale X y D k :=
    (copy.frame _ (by rw [ColumnRAM.mem_transpose]; omega)).trans prod
  have dim : m ≤ (window a m n k w).hi := by
    have bound := gl.pEnd
    rw [Nat.succ_mul] at bound
    omega
  obtain ⟨u, finish, out⟩ := export_exact tl dim hn cache zf pf
  exact ⟨b, d, e, f, u, setup, input, cut, done, prep, src, prod, copy.toExactRun, cache,
    finish, out⟩

theorem exact_run (header : Header c L m n D a k v) (lay : Layout L m n a)
    (data : GramRAM.Packed v a.cols X y) (hk : k < n) (hn : n ≤ m)
    (ind : LinearIndependent ℚ (GramCore.basis X).col)
    (small : GramRAM.Small w X y) (denBits : bits D ≤ w) :
    ∃ u, ExactRun (window a m n k w) projectText v u (ticks m n k) (writes a m n k) ∧
      Output a X y D k u := by
  obtain ⟨_, _, _, _, u, steps⟩ := stages header lay data hk hn ind small denBits
  exact ⟨u, steps.path, steps.result⟩

/-- The physical composable call does not require rational interpretation. -/
theorem runs (header : Header c L m n D a k v) (lay : Layout L m n a)
    (data : GramRAM.Packed v a.cols X y) (hk : k < n) (hn : n ≤ m)
    (ind : LinearIndependent ℚ (GramCore.basis X).col)
    (small : GramRAM.Small w X y) (denBits : bits D ≤ w) :
    Runs (window a m n k w) projectText v (ticks m n k) (writes a m n k) (Output a X y D k) ∧
    PrefixIn projectText v (ticks m n k) (writes a m n k) := by
  obtain ⟨_, path, out⟩ := exact_run header lay data hk hn ind small denBits
  exact ⟨path.runs out, path.writes⟩

/-- This applies to every prefix of the actual run, including the cut and
both gathers. Word 257 is also preserved. -/
structure Preserved (a : Bases) (m n k : ℕ) (v u : Memory) : Prop where
  registers : ∀ i, 240 ≤ i → i ≤ 255 → u i = v i
  high : ∀ i, 257 ≤ i → i < a.free → u i = v i
  beyond : ∀ i, frontier a m n k ≤ i → u i = v i
  reserved : u 233 = v 233 ∧ u 234 = v 234 ∧ ∀ i, 236 ≤ i → i ≤ 238 → u i = v i

theorem preserved (lay : Layout L m n a) (hk : k < n)
    (fr : SameOutside (writes a m n k) v u) : Preserved a m n k v u := by
  have hp := free_high lay
  have last := cut_end a m hk
  have base : a.free ≤ q a m n k := by unfold q source; omega
  refine ⟨fun i lo hi => fr i ?_, fun i lo hi => fr i ?_, fun i hi => fr i ?_,
    fr 233 ?_, fr 234 ?_, fun i lo hi => fr i ?_⟩ <;> rw [mem_writes] <;> omega

theorem Preserved.header (h : Preserved a m n k v u) (hdr : Header c L m n D a k v) :
    Header c L m n D a k u := by
  constructor <;> rw [h.registers _ (by decide) (by decide)]
  all_goals first
    | exact hdr.rank | exact hdr.rows | exact hdr.length | exact hdr.den
    | exact hdr.cols | exact hdr.change | exact hdr.next | exact hdr.index
    | exact hdr.left | exact hdr.main | exact hdr.source | exact hdr.divisor
    | exact hdr.saving | exact hdr.width | exact hdr.one | exact hdr.zero

theorem Preserved.packed (h : Preserved a m n k v u) (lay : Layout L m n a)
    (data : GramRAM.Packed v a.cols X y) : GramRAM.Packed u a.cols X y := by
  intro j hj i
  have hi := original_end lay
  rw [Nat.succ_mul] at hi
  have := lay.colsHigh
  have := Nat.mul_le_mul_right m hj
  exact (h.high _ (by omega) (by omega)).trans (data j hj i)

theorem Preserved.clean (h : Preserved a m n k v u) (old : Guest.Clean a.free v) :
    Guest.Clean (frontier a m n k) u := by
  intro i hi
  rw [h.beyond i hi]
  exact old i (by unfold frontier q source at hi; omega)

#print axioms stages
#print axioms Stages.path
#print axioms exact_run
#print axioms runs
#print axioms preserved
#print axioms Preserved.header
#print axioms Preserved.packed
#print axioms Preserved.clean
end CVPRelease.ProjectRows
