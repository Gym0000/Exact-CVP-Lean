import ExactCVP.ReleaseChartPackBudget

/-! # One chart for every compatible tree and child list -/

namespace CVPRelease.ChartPack

open LinftySVP.Algorithm (Memory bits addressBits Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LevelReuse (Cache)
open Edge (ExactRun)

variable {d r c : ℕ} {a : Plan d r c} {C : Cache (15*d+r)} {W : Window}
    {s u : Memory}

open CVP.BinaryFiber (Maps)
open EndLeaf (Request)
open GramRebase (cache Represents)

variable {m : ℕ} {D : ℤ} {X : GramCore.Data m (15*d+r)} {t : GramCore.Column m}
  {q : Request d r m c}

noncomputable def pairWords (a : Plan d r c) (C : Cache (15*d+r)) :=
  (List.ofFn fun i => qw ((a.fields C).q i)).flatten

theorem Output.pairs (o : Output a C s) : WordsAt s a.pairs (pairWords a C) := by
  rw [pairWords,ShearRAM.words_rows _ (stride:=2) (fun _ => rfl)]
  intro i
  rw [Nat.mul_comm]
  exact o.scan.pairs i

theorem Output.unsheared (o : Output a C s) :
    WordsAt s a.F (zm (ShearRAM.cacheLines C a.hk) ++ vw (ShearRAM.cacheTargets C a.hk)) := by
  rw [ShearRAM.words_append,ShearRAM.matrix_length]
  exact ⟨o.lines,o.targets⟩

theorem Output.diagonal (o : Output a C s) (M : Maps (15*d) r) :
    WordsAt s a.delta (vw fun i : Fin c => Shear.T M a.J (i.castLE a.hk) (i.castLE a.hk)) := by
  have dg := o.scan.input.deltas
  rw [a.fields_eq C M] at dg
  exact Edge.rowAt_iff_words.mp dg

/-- The input variance is the actual squared width, after the leaf's
level-specific choice. The child list and the matrix are unrestricted. -/
structure Compatible (a : Plan d r c) (D : ℤ) (X : GramCore.Data m (15*d+r))
    (t : GramCore.Column m) (q : Request d r m c) : Prop where
  rep : Represents X t D q.A q.t
  full : LinearIndependent ℚ q.A.col
  level : a.J = q.J
  rank : a.nOrig = q.nOrig
  variance : a.Q = q.base.variance

theorem Compatible.matrix (b : Compatible a D X t q) (M : Maps (15*d) r) :
    Compatible a D X t {q with M := M} :=
  ⟨b.rep,b.full,b.level,b.rank,b.variance⟩

theorem Compatible.fields (b : Compatible a D X t q) (B : Cache (15*d+r)) :
    a.fields B = CacheLeaf.fields B q := by
  rw [a.fields_eq B q.M,b.level,b.variance]
  rfl

theorem Compatible.prec (b : Compatible a D X t q) : a.precision = q.base.leaf.p := by
  rw [Plan.precision,b.rank]
  rfl

theorem Compatible.peak (b : Compatible a D X t q) :
    (a.fields (cache D X t)).peak c = q.base.leaf.w := by
  rw [b.fields]
  exact CacheLeaf.peak b.rep b.full q.M q.J q.hk q.base.variance

theorem Compatible.stride (b : Compatible a D X t q) :
    a.stride (cache D X t) = LeafPorts.stride q := by
  rw [Plan.stride,b.peak,b.prec]
  rfl

theorem Compatible.words (b : Compatible a D X t q) :
    let C := cache D X t
    pairWords a C = q.base.leaf.problem.widths ∧
    ShearRAM.tableWords C (Shear.T q.M a.J) a.hk = q.base.leaf.problem.rows := by
  intro B
  rw [pairWords,b.fields,b.level]
  exact ⟨(CacheLeaf.arrays b.rep b.full).2,(CacheLeaf.arrays b.rep b.full).1⟩

/-- Only the result of the future row calculation depends on the matrix.
The first two arrays hold integers before the multiplication. -/
structure Identity (a : Plan d r c) (C : Cache (15*d+r)) (q : Request d r m c)
    (s : Memory) : Prop where
  lines : WordsAt s a.F (zm (ShearRAM.cacheLines C q.hk))
  targets : WordsAt s (a.F+c*(15*d+r)) (vw (ShearRAM.cacheTargets C q.hk))
  diagonal : WordsAt s a.delta (vw fun i : Fin c =>
    Shear.T q.M q.J (i.castLE q.hk) (i.castLE q.hk))
  table : ShearRAM.tableWords C (Shear.T q.M q.J) q.hk = q.base.leaf.problem.rows
  pairs : WordsAt s a.pairs q.base.leaf.problem.widths
  words : pairWords a C = q.base.leaf.problem.widths
  prepared : CacheLeaf.Prepared q a.pairs q.base.leaf.p s
  stride : s 158 = (LeafPorts.stride q : ℤ)
  peak : q.base.leaf.w ≤ 4*a.H C + 1
  fits : ∀ i, ShearRAM.Fits (ShearRAM.atRow C (Shear.T q.M q.J) q.hk i)
    (CacheLeaf.shearBits C q)

theorem Output.identity (o : Output a (cache D X t) s) (b : Compatible a D X t q) :
    Identity a (cache D X t) q s := by
  have out := o.scan
  unfold ScanResult at out
  rw [b.fields,b.prec] at out
  obtain ⟨prepared,small⟩ := CacheLeaf.prepared b.rep b.full out
  obtain ⟨widths,table⟩ := b.words
  have diag := o.diagonal q.M
  rw [b.level] at table diag
  exact ⟨o.lines,o.targets,diag,table,widths ▸ o.pairs,widths,prepared,
    o.stride.trans (congrArg Nat.cast b.stride),small,CacheLeaf.fits b.rep b.full⟩

/-- No existential choice of a chart for a particular matrix. All the
equalities hold in the same returned memory. -/
theorem Output.all_matrices (o : Output a (cache D X t) s)
    (b : Compatible a D X t q) (M : Maps (15*d) r) :
    Identity a (cache D X t) {q with M := M} s :=
  o.identity (b.matrix M)

/-- Install a new matrix and descriptors later. The two shared source
arrays alone need to survive that installation. -/
theorem Identity.batch (h : Identity a C q s) {mat dst : ℕ}
    (keep : ∀ i, a.F ≤ i → i < a.delta → u i = s i)
    (desc : WordsAt u 210 [(15*d+r : ℕ),c,a.F,a.target,mat,dst])
    (matrix : WordsAt u mat (zm (Shear.T q.M q.J))) :
    CacheLeaf.RowsInput C q ⟨a.F,a.target,mat,dst⟩ u := by
  simp only [wordsAt_cons,wordsAt_nil,and_true] at desc
  obtain ⟨n,cut,ln,tg,pt,out⟩ := desc
  refine ⟨n,cut,ln,tg,pt,out,fun i => ?_,fun i => ?_,matrix⟩
  · have len := i.isLt
    have lt := lt_of_lt_of_eq len (ShearRAM.matrix_length _)
    exact (keep (a.F+i.val) (Nat.le_add_right ..) (by unfold Plan.delta Plan.target; omega)).trans (h.lines i)
  · have len := i.isLt
    have lt : i.val < c := lt_of_lt_of_eq len (by rw [vw,List.length_ofFn])
    exact (keep (a.target+i.val) (by unfold Plan.target; omega)
      (by unfold Plan.delta; omega)).trans (h.targets i)

#print axioms Compatible.words
#print axioms Output.identity
#print axioms Output.all_matrices
#print axioms Identity.batch

end CVPRelease.ChartPack
