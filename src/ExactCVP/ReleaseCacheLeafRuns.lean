import ExactCVP.ReleaseCacheLeafMath

/-! # The two fixed writers on a scaled cache -/

namespace CVPRelease.CacheLeaf

open LinftySVP.Algorithm (Memory bits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber RationalChart
open GramRebase (Represents cache)
open LevelReuse (Cache)
open EndLeaf (Request)

variable {d r m n c p H : ℕ} {D : ℤ} {X : GramCore.Data m (15*d+r)} {y : GramCore.Column m}
    {q : Request d r m c} {C : Cache (15*d+r)} {s : ShearRAM.Pointers} {v : VarianceRAM.Bases}
    {W : Window} {u : Memory}

/-- Only the prefix of the two arrays actually traversed by the row writer. -/
def rowBits (F : Cache n) (cut : c ≤ n) :=
  RationalReader.maximum fun i : Fin c =>
    max (ScalarBounds.bits (F.target (i.castLE cut)).natAbs)
      (RationalReader.maximum fun j => ScalarBounds.bits (F.entries (i.castLE cut) j).natAbs)

def shearBits (C : Cache (15*d+r)) (q : Request d r m c) :=
  ShearRAM.levelBits (rowBits C q.hk) q.J

def fields (C : Cache (15*d+r)) (q : Request d r m c) :=
  VarianceRAM.fields C q.M q.J q.hk q.base.variance

/-- Signed data read by the batch loop. -/
abbrev RowsInput (C : Cache (15*d+r)) (q : Request d r m c) (s : ShearRAM.Pointers) :=
  ShearRAM.BatchInput s C (Shear.T q.M q.J) q.hk

/-- The exact physical reservation at the specified precision. -/
abbrev Prepared (q : Request d r m c) (dst p : ℕ) :=
  VarianceRAM.Prepared (levelWidthSq q.A q.M q.J q.hk q.base.variance) dst q.base.leaf.w p

variable (rep : Represents X y D q.A q.t) (full : LinearIndependent ℚ q.A.col)
include rep full

theorem fits (i : Fin c) :
    ShearRAM.Fits (ShearRAM.atRow (cache D X y) (Shear.T q.M q.J) q.hk i)
      (shearBits (cache D X y) q) := by
  let F := cache D X y
  have hi : max (bits (F.target (i.castLE q.hk)))
      (RationalReader.maximum fun j => bits (F.entries (i.castLE q.hk) j)) ≤ rowBits F q.hk :=
    by
      have h := VarianceRAM.maximum_le.mp (le_refl (rowBits F q.hk)) i
      unfold rowBits at h ⊢
      simp only [ScalarBounds.bits_eq_size] at h ⊢
      exact h
  obtain ⟨target, each⟩ := max_le_iff.mp hi
  exact (ShearRAM.level_sizes F q.M q.J (i.castLE q.hk)
    (VarianceRAM.maximum_le.mp each) target).fits (scalar rep full q.M q.J _).1

/-- The destination is the reader's exact descending array. The integer
sources and the six descriptors survive this pass. -/
theorem rows_runs (l : ShearRAM.BatchLayout W s (15*d+r) c)
    (wide : ShearRAM.width (15*d+r) (shearBits (cache D X y) q) ≤ W.width)
    (h : RowsInput (cache D X y) q s u) :
    Runs W ShearRAM.batchText u (ShearRAM.batchTicks (15*d+r) (shearBits (cache D X y) q) c)
      (ShearRAM.batchWrites s.dst (15*d+r) c) (fun z =>
        WordsAt z s.dst q.base.leaf.problem.rows ∧ RowsInput (cache D X y) q s z ∧
        ∀ i : Fin c, WordsAt z (ShearRAM.loc s (15*d+r) i).dst
          (LevelReuse.words (cache D X y) q.M q.J (i.castLE q.hk))) := by
  apply (ShearRAM.batch_runs l wide (fits rep full) h).result
  intro z fr out
  refine ⟨?_, h.frame l fr, fun i => ShearRAM.table_iff.mp out i⟩
  rw [← (arrays rep full).1]
  exact out

theorem prepared (o : VarianceRAM.Output (fields (cache D X y) q) v H p u) :
    Prepared q v.qs p u ∧ q.base.leaf.w ≤ VarianceRAM.rawWidth H := by
  have eq := fields_q rep full q.M q.J q.hk q.base.variance
  have mx : (fields (cache D X y) q).peak c = q.base.leaf.w :=
    peak rep full q.M q.J q.hk q.base.variance
  refine ⟨⟨fun i => ?_, o.prog.peak.trans (congrArg Nat.cast mx), ?_, ?_,
    o.input.cut, o.input.dst, o.input.prec,
    RationalReader.enough q.A q.hk q.M q.J q.base.variance, ?_⟩, mx.ge.trans o.prog.small⟩
  · rw [← eq]
    exact o.pairs i
  · rw [o.stride, mx]
  · rw [o.total, mx]
  · rw [← mx, VarianceRAM.Data.peak_full, fields, eq]

/-- The result exposes the whole list, the pairs by index, the maximum,
the stride and the product, all after normalization. -/
theorem variance_runs (l : VarianceRAM.Layout W v c (fields (cache D X y) q).fieldBits p)
    (h : VarianceRAM.Input (fields (cache D X y) q) v p u) :
    let x := fields (cache D X y) q
    Runs W VarianceRAM.text u (VarianceRAM.ticks c x.fieldBits) (VarianceRAM.writes v.qs c)
      (fun z => Prepared q v.qs p z ∧ WordsAt z v.qs q.base.leaf.problem.widths ∧
        q.base.leaf.w ≤ VarianceRAM.rawWidth x.fieldBits ∧ VarianceRAM.Input x v p z) := by
  intro x
  apply (VarianceRAM.runs l h le_rfl).result
  intro z _ o
  obtain ⟨ready, small⟩ := prepared rep full o
  refine ⟨ready, ?_, small, o.input⟩
  rw [← (arrays rep full).2]
  rw [ShearRAM.words_rows _ (stride := 2) (fun _ => rfl)]
  intro i
  rw [Nat.mul_comm]
  exact o.pairs i

/-- Individual entry points, with intrinsic budgets and no width inputs. -/
theorem writers (sep : ShearRAM.Separated s (15*d+r) c)
    (apart : VarianceRAM.Separate v c) :
    let F := cache D X y
    let n := 15*d+r
    let w := shearBits F q
    let x := fields F q
    (∀ u, RowsInput F q s u →
      Runs (ShearRAM.window s n w c) ShearRAM.batchText u (ShearRAM.batchTicks n w c)
        (ShearRAM.batchWrites s.dst n c) (fun z => WordsAt z s.dst q.base.leaf.problem.rows)) ∧
    (∀ p u, VarianceRAM.Input x v p u →
      Runs (VarianceRAM.window v c x.fieldBits p) VarianceRAM.text u
        (VarianceRAM.ticks c x.fieldBits) (VarianceRAM.writes v.qs c)
        (fun z => Prepared q v.qs p z ∧ WordsAt z v.qs q.base.leaf.problem.widths)) := by
  intro F n w x
  exact ⟨fun _ h => (rows_runs rep full (sep.batch w) le_rfl h).result fun _ _ o => o.1,
    fun _ _ h => (variance_runs rep full (VarianceRAM.tight apart _ _) h).result
      fun _ _ o => ⟨o.1, o.2.1⟩⟩

#print axioms rowBits
#print axioms fields
#print axioms writers

end CVPRelease.CacheLeaf
