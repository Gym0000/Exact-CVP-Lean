import ExactCVP.ReleaseHeadRatePolynomial

/-! # A common scalar budget over all draws and both placements -/

namespace CVPRelease.HeadRate

open EndLeaf (Request)
open TreeHead (Args keyed)
open ForestLoop (Batch)
open FreshForest (job tables offset prepareTime)
open CVP.BinaryFiber (Maps)
open CVP.Parameters

variable {D c pc b U : ℕ} {a : Args} {t : Batch} {q : Request t.d t.r D c}

/-- All fields refer to the very job installed by the selected head.
The right endpoint includes exactly the requested output bank. -/
structure Limits (t : Batch) (a : Args) (J : LeafBatch.Job t.d t.r D c) (U : ℕ) : Prop where
  width : J.W.width ≤ U
  field : J.H ≤ U
  child : J.Y ≤ U
  scan : J.q.base.leaf.w ≤ J.H
  radius : J.R ≤ U
  each : ∀ i ≤ J.k, leafRadius J i ≤ U
  tape : J.q.reader.count ≤ U
  start : a.p ≤ J.dst
  destination : J.dst ≤ a.p + U
  stop : J.stop = J.dst + a.k*t.n
  top : J.stop ≤ a.p + U + a.k*t.n
  dstBits : J.dst.size ≤ U
  ptrBits : ∀ i ≤ J.k, (J.ptr i).size ≤ U
  stopBits : J.stop.size ≤ U

theorem Selected.limits {J : LeafBatch.Job t.d t.r D c}
    (h : Selected (t := t) J a b) (le : scalar b ≤ U) : Limits t a J U := by
  unfold scalar at le
  exact ⟨h.width.trans (by omega),h.field.trans (by omega),h.child.trans (by omega),h.scan,
    h.radius.trans (by omega),fun i hi => (h.each i hi).trans (by omega),
    h.tape.trans (by omega),h.start,
    h.destination.trans (Nat.add_le_add_left (by omega) _),h.stop,
    h.top.trans (Nat.add_le_add_right (Nat.add_le_add_left (by omega) _) _),
    h.dstBits.trans (by omega),fun i hi => (h.ptrBits i hi).trans (by omega),
    h.stopBits.trans (by omega)⟩

/-- All these quantities are definitionally independent of the key,
including the cache cost and the selected result width. -/
theorem invariant (mode : Bool) (a : Args) (q : Request t.d t.r D c) (pc : ℕ)
    (M N : Maps (15*t.d) t.r) :
    let J := job mode t a q pc M
    let K := job mode t a q pc N
    prepareTime (t := t) mode a (keyed q M) pc = prepareTime (t := t) mode a q pc ∧
    J.H = K.H ∧ J.Y = K.Y ∧ J.R = K.R ∧ J.W = K.W ∧
    J.q.reader.count = K.q.reader.count ∧ J.dst = K.dst ∧ J.stop = K.stop ∧
    ∀ i, leafRadius J i = leafRadius K i :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ => rfl⟩

structure Uniform (t : Batch) (a : Args) (q : Request t.d t.r D c)
    (pc : ℕ) (mode : Bool) (U : ℕ) : Prop where
  time : prepareTime (t := t) mode a q pc ≤ U
  ports : (LeafPorts.params q (tables mode t a c) a.k).radius (LeafPorts.mass q)
    (pc+offset mode) ≤ U
  combined : LeafPorts.combinedRadius q (tables mode t a c) a.k (pc+offset mode) ≤ U
  tape : q.reader.count ≤ U
  extra : overhead mode t q ≤ U
  keys : ∀ M, Limits t a (job mode t a q pc M) U

theorem uniform (s : ReaderSize q b) (x : SiteSize a pc b)
    (full : LinearIndependent ℚ q.A.col) (pos : 0 < q.Q) (old : Before a)
    (le : scalar b ≤ U) (mode : Bool) : Uniform t a q pc mode U := by
  have z := le
  unfold scalar at z
  exact ⟨(prepare_le (t := t) s x full pos mode).trans (by omega),
    (LeafPorts.radius_le pos _ _ _).trans
      ((budget_le (t := t) s x full pos mode).trans (by omega)),
    (combined_le (t := t) s x full pos mode).trans (by omega),
    (s.tape full pos).trans (by omega),(overhead_le (t := t) s full pos mode).trans (by omega),
    fun M => (selected (t := t) s x full pos old mode M).limits le⟩

/-- The public numerical bound has no external size or layout parameters. -/
theorem from_input (full : LinearIndependent ℚ q.A.col) (pos : 0 < q.Q)
    (old : Before a) (pc : ℕ) (mode : Bool) :
    Uniform t a q pc mode (scalar (inputSize a q pc)) := by
  obtain ⟨s,x⟩ := sizes (le_refl (inputSize a q pc))
  exact uniform s x full pos old le_rfl mode

/-- Every scalar observation in Limits has rate zero by domination.
No supremum over requests or keys is needed. -/
theorem uniform_rate {B : Cost} (hb : HasRate B 0) :
    ∃ U : Cost, HasRate U 0 ∧
      ∀ (n L : ℕ) (t : Batch) (a : Args) {D c : ℕ} (q : Request t.d t.r D c)
        (pc : ℕ) (mode : Bool), ReaderSize q (B n L) → SiteSize a pc (B n L) →
        LinearIndependent ℚ q.A.col → 0 < q.Q → Before a → Uniform t a q pc mode (U n L) :=
  ⟨_,scalar_rate hb,fun _ _ _ _ _ _ _ _ mode s x full pos old =>
    uniform s x full pos old le_rfl mode⟩

/-- A convenient specialization with one cap for each kind of input.
The old cursor, counters, child count, and code address can have any
finite exponential rate. The additive output increment keeps that rate
when the common rate is nonnegative. -/
def meter (small large : ℕ) := scalar (small + ScalarBounds.bits large)

theorem meter_rate {B K : Cost} {r : ℝ} (hb : HasRate B 0) (hk : HasRate K r) :
    HasRate (fun n L => meter (B n L) (K n L)) 0 := by
  simp only [meter,ScalarBounds.bits_eq_size]
  exact scalar_rate (hb.add (LinkRate.addressBits_rate hk))

theorem increment_rate {B K : Cost} {r : ℝ} (hr : 0 ≤ r)
    (hb : HasRate B 0) (hk : HasRate K r) :
    HasRate (fun n L => meter (B n L) (K n L) + K n L * B n L) r :=
  ((meter_rate hb hk).raise hr).add (LinkRate.mul_zero_rate hk hb)

structure Inputs (t : Batch) (a : Args) (q : Request t.d t.r D c) (pc small large : ℕ) : Prop where
  ambient : D ≤ small
  rank : t.n ≤ small
  orig : q.nOrig ≤ small
  index : q.i ≤ small
  level : q.J ≤ small
  inner : a.j ≤ small
  wire : LevelBits.inputWidth q.A q.t ≤ small
  scale : ScalarBounds.ratBits q.Q ≤ small
  words : EndLeaf.childWidth q.base ≤ small
  length : q.xs.length ≤ large
  marks : a.k ≤ large
  cursor : a.p ≤ large
  cap : a.cap ≤ large
  used : a.used ≤ large
  concat : a.concat ≤ large
  left : a.remaining ≤ large
  code : pc ≤ large

theorem Inputs.bound {B K : ℕ} (h : Inputs t a q pc B K)
    (full : LinearIndependent ℚ q.A.col) (pos : 0 < q.Q) (old : Before a)
    (mode : Bool) :
    Uniform t a q pc mode (meter B K) ∧
      ∀ M, (job mode t a q pc M).stop ≤ a.p + (meter B K + K*B) := by
  have sm {i : ℕ} (e : i ≤ B) : i ≤ B + ScalarBounds.bits K := e.trans (Nat.le_add_right ..)
  have lg {i : ℕ} (e : i ≤ K) : i.size ≤ B + ScalarBounds.bits K :=
    (Nat.size_le_size e).trans ((ScalarBounds.bits_eq_size K).symm.trans_le (Nat.le_add_left ..))
  have s : ReaderSize q (B + ScalarBounds.bits K) :=
    ⟨sm h.ambient,sm h.rank,sm h.orig,sm h.index,sm h.level,sm h.wire,sm h.scale,
      lg h.length,sm h.words⟩
  have x : SiteSize a pc (B + ScalarBounds.bits K) :=
    ⟨sm h.inner,lg h.marks,lg h.cursor,lg h.cap,lg h.used,lg h.concat,lg h.left,lg h.code⟩
  have u : Uniform t a q pc mode (meter B K) := uniform s x full pos old le_rfl mode
  exact ⟨u,fun M => (u.keys M).top.trans ((Nat.add_le_add_left
    (Nat.mul_le_mul h.marks h.rank) _).trans_eq (Nat.add_assoc ..))⟩

#print axioms meter
#print axioms Selected.limits
#print axioms invariant
#print axioms uniform
#print axioms from_input
#print axioms uniform_rate
#print axioms meter_rate
#print axioms increment_rate
#print axioms Inputs.bound

end CVPRelease.HeadRate
