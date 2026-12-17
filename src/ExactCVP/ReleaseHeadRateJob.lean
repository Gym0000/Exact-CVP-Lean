import ExactCVP.ReleaseHeadRateAllocation

/-! # The real job and every possible leaf address -/

namespace CVPRelease.HeadRate

open EndLeaf (Request)
open TreeHead (Args keyed)
open ForestLoop (Batch)
open FreshForest (job tables offset)
open CVP.BinaryFiber (Maps)

variable {d r D c b pc : ℕ} {a : Args} {t : Batch} {q : Request t.d t.r D c}
  {mode : Bool} {M : Maps (15*t.d) t.r}

/-- The only old address inequalities needed by the numerical proof. -/
structure Before (a : Args) : Prop where
  sums : a.sums ≤ a.p
  table : a.table ≤ a.p
  rows : a.rows ≤ a.p
  pairs : a.qs ≤ a.p

theorem before_of_fit {u : Request d r D c} (fit : TreeHead.Fit a u) : Before a :=
  ⟨(Nat.le_add_right ..).trans fit.sums,(Nat.le_add_right ..).trans fit.records,
   fit.rows,(Nat.le_add_right ..).trans fit.pairs⟩

def wordBound (b : ℕ) :=
  2 * (b + CenterBits.outputGrowth b (fieldBound b) (Nat.pow b 3) + (b+2)) + b

def radiusBound (b : ℕ) :=
  9*portBound b + 6*b + Nat.pow b 3 + fieldBound b + 16

/-- This is the radius used after the save, guard, and fresh tape
instructions, at the actual per-iteration output pointer. -/
def leafRadius (J : LeafBatch.Job d r D c) (i : ℕ) :=
  EndLeaf.size J.q.base J.a J.p (J.ptr i) (J.site+15) J.H J.Y

theorem leafRadius_le (J : LeafBatch.Job d r D c) {i : ℕ} (hi : i ≤ J.k) :
    leafRadius J i ≤ J.R := by
  have := J.ptr_bits hi
  simp only [leafRadius,LeafBatch.Job.R,EndLeaf.size,EndLeaf.radius,EndLeaf.baseBits,
    ScalarBounds.bits_eq_size]
  omega

/-- No width of a temporary result is a parameter. -/
theorem word_le (s : ReaderSize q b) (mode : Bool) (a : Args)
    (pc : ℕ) (M : Maps (15*t.d) t.r) :
    (job mode t a q pc M).W.width ≤ wordBound b := by
  change 2 * (EndLeaf.childWidth q.base +
    CenterBits.outputGrowth t.n (EndLeaf.fieldWidth q.base) (Nat.pow q.nOrig 3) +
    ShearRAM.shearBits q.J) + ScalarBounds.bits t.n ≤ _
  have n : t.n ≤ b := s.rank
  have bits : ScalarBounds.bits t.n ≤ b :=
    (ScalarBounds.bits_eq_size _).trans_le ((Setup.size_self _).trans n)
  have shear : ShearRAM.shearBits q.J ≤ b+2 := by
    have := s.level
    unfold ShearRAM.shearBits
    omega
  have := s.orig
  have := s.words
  have := s.field
  simp only [wordBound,CenterBits.outputGrowth,Nat.pow_eq]
  gcongr

theorem combined_le (s : ReaderSize q b) (x : SiteSize a pc b)
    (full : LinearIndependent ℚ q.A.col) (pos : 0 < q.Q) (mode : Bool) :
    LeafPorts.combinedRadius q (tables mode t a c) a.k (pc+offset mode) ≤ radiusBound b := by
  have := budget_le (t := t) s x full pos mode
  have := s.rank
  have := Nat.pow_le_pow_left s.orig 3
  have := s.children
  have := s.field
  have := s.words
  have := s.level
  have := x.marks
  simp only [LeafPorts.combinedRadius,radiusBound,Nat.pow_eq]
  omega

theorem bases_before (old : Before a) (mode : Bool) (t : Batch) (c : ℕ) :
    let B := tables mode t a c
    B.sums ≤ B.free ∧ B.table ≤ B.free ∧ B.rows ≤ B.free ∧
      B.qs ≤ B.free ∧ B.mat ≤ B.free := by
  intro B
  have p := TreeHead.Cached.grow a t.d t.r
  have mat : (a.draw t.d t.r).square ≤ (a.draw t.d t.r).next :=
    (Nat.le_add_right ..).trans (TreeHead.matrix_end ..)
  have top : (a.draw t.d t.r).next ≤ B.free := by
    cases mode
    · exact le_rfl
    · exact Nat.le_add_right ..
  have h := p.trans top
  refine ⟨?_,?_,?_,?_,?_⟩
  · cases mode <;> exact old.sums.trans h
  · cases mode <;> exact old.table.trans h
  · cases mode
    · exact old.rows.trans h
    · exact top
  · cases mode <;> exact old.pairs.trans h
  · cases mode <;> exact mat.trans top

/-- Nine bit lengths including the relocated entry after the tape writer.
Only an ordering of old bases is used, even for the direct image. -/
theorem base_bits {u : Request d r D c} {B : LeafPorts.Bases} {k start : ℕ}
    (old : B.sums ≤ B.free ∧ B.table ≤ B.free ∧ B.rows ≤ B.free ∧
      B.qs ≤ B.free ∧ B.mat ≤ B.free)
    (dst : (LeafPorts.dest u B).size ≤ b) (code : (start+63).size ≤ b) :
    let J := LeafPorts.job u B k start
    EndLeaf.baseBits J.a J.p J.dst (J.pc+28) ≤ 9*b := by
  have vec : (B.free+u.reader.count).size ≤ b :=
    (Nat.size_le_size (Nat.le_add_right _ (15*d+r))).trans dst
  have free := (Nat.size_le_size (Nat.le_add_right ..)).trans vec
  have base {i : ℕ} (hi : i ≤ B.free) := (Nat.size_le_size hi).trans free
  obtain ⟨hs,ht,hr,hq,hm⟩ := old
  have := base hs
  have := base ht
  have := base hr
  have := base hq
  have := base hm
  simp only [LeafPorts.job,LeafPorts.bases,EndLeaf.baseBits,PickRow.baseBits,
    ScalarBounds.bits_eq_size,show start+35+28 = start+63 from rfl]
  omega

theorem job_radius (s : ReaderSize q b) (x : SiteSize a pc b)
    (full : LinearIndependent ℚ q.A.col) (pos : 0 < q.Q) (old : Before a)
    (mode : Bool) (M : Maps (15*t.d) t.r) :
    (job mode t a q pc M).R ≤ radiusBound b := by
  let J := job mode t a q pc M
  have dst := destination_bits (t := t) s x full pos mode M
  have code : (pc+offset mode+63).size ≤ portBound b := by
    rw [add_assoc]
    have lit : (offset mode+63).size ≤ 9 := by cases mode <;> decide
    have := x.code
    unfold portBound
    apply ScalarBounds.size_add (a := 19*b + strideBound b + Nat.pow b 3 + 48) <;> omega
  have addr : EndLeaf.baseBits J.a J.p J.dst (J.pc+28) ≤ 9*portBound b :=
    base_bits (u := keyed q M) (k := a.k) (bases_before old mode t c) dst code
  have log : J.q.xs.length.size = Nat.log 2 J.q.xs.length + 1 := J.q.base.leaf.log_size
  have n := s.rank
  have prec : J.q.nOrig^3 ≤ b^3 := Nat.pow_le_pow_left s.orig 3
  have len : J.q.xs.length.size ≤ b := s.children
  have level : J.q.J ≤ b := s.level
  have fields : J.H ≤ fieldBound b := s.field
  have child : J.Y ≤ b := s.words
  have marks : J.k.size ≤ b := x.marks
  change J.R ≤ _
  rw [J.radius_eq,← log]
  simp only [radiusBound,Nat.pow_eq]
  omega

/-- Uniform in the key and in the iteration. The last pointer is
included to cover the bump performed at the end of the last pass. -/
structure Selected (J : LeafBatch.Job t.d t.r D c) (a : Args) (b : ℕ) : Prop
    extends Allocation (t := t) J a b where
  field : J.H ≤ fieldBound b
  child : J.Y ≤ b
  scan : J.q.base.leaf.w ≤ J.H
  tape : J.q.reader.count ≤ tapeBound b
  width : J.W.width ≤ wordBound b
  radius : J.R ≤ radiusBound b
  each : ∀ i ≤ J.k, leafRadius J i ≤ radiusBound b

theorem selected (s : ReaderSize q b) (x : SiteSize a pc b)
    (full : LinearIndependent ℚ q.A.col) (pos : 0 < q.Q) (old : Before a)
    (mode : Bool) (M : Maps (15*t.d) t.r) :
    Selected (t := t) (job mode t a q pc M) a b := by
  have r := job_radius (t := t) s x full pos old mode M
  exact ⟨allocate (t := t) s x full pos mode M,s.field,s.words,
    EndLeaf.reservation (c := q.base) (EndLeaf.chart full pos),
    s.tape full pos,word_le (t := t) s mode a pc M,r,
    fun _ hi => (leafRadius_le _ hi).trans r⟩

#print axioms wordBound
#print axioms radiusBound
#print axioms leafRadius
#print axioms before_of_fit
#print axioms leafRadius_le
#print axioms word_le
#print axioms combined_le
#print axioms bases_before
#print axioms base_bits
#print axioms job_radius
#print axioms selected

end CVPRelease.HeadRate
