import ExactCVP.ReleaseGroupGateCode

/-! # Resident data, worker returns, and the paired stream -/

namespace CVPRelease.GroupGate

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Coeff)
open Edge (TableAt RowAt ExactRun)
open GroupBuild (Below)
open TileRows (hashPairs chosen)
open FlexBucket (emitted pairedIDs)


/-- Addresses are word indices. The six read-only inputs may alias. -/
structure Data (m n : ℕ) where
  c : CVP.Parameters.Schedule
  C : Twice.Cleared m n
  xs : List (Coeff n)
  ys : List (Coeff n)
  shift : Coeff n
  matrix : ℕ
  first : ℕ
  second : ℕ
  rows : ℕ
  other : ℕ
  offset : ℕ
  p : ℕ

namespace Data

variable {m n : ℕ} (D : Data m n)

abbrev u := D.xs.length
abbrev v := D.ys.length
abbrev Q := Meter.limit D.c n
abbrev Draw := BucketDraw.Sample D.u n
def base := BucketDraw.out D.u n D.p

/-- This is the pre-draw calling convention of the existing joint worker. -/
abbrev Bucket (s : Memory) := BucketJoint.Input D.rows D.p D.Q D.xs s
abbrev Paid (P : Program) (t : State) (a : D.Draw) (y : State) (i : ℕ) :=
  BucketJoint.Paid P t D.rows D.p D.Q D.xs a y i

def sources (e : ℕ) : GroupBuild.Sources :=
  ⟨D.matrix,D.first,D.second,D.rows,D.other,D.offset,D.base,D.base+2*e⟩

/-- A price parameter computed from the six original regions alone. -/
def width (s : Memory) := GroupBuild.signedWidth s (D.sources 0) D.u D.v m n

variable (a : D.Draw)

abbrev K := (hashPairs a D.xs).length
abbrev total := D.u + D.v + D.K a
abbrev Pass := D.total a ≤ D.Q
abbrev e := emitted D.Q a D.xs
abbrev ids := pairedIDs D.Q a D.xs
abbrev src := D.sources (D.e a)
abbrev plan := GroupBuild.plan (D.src a) (D.e a) D.v m n
abbrev groups := GroupBuild.groups D.xs.get (D.ids a)
abbrev request : BudgetGate.Request := ⟨D.c,n,D.u,D.v,D.K a⟩
abbrev Built := GroupBuild.Built (D.plan a) D.C D.xs.get D.ys.get D.shift (D.ids a)
abbrev BuildEntry := GroupBuild.Entry (D.src a) D.C D.xs.get D.ys.get D.shift (D.ids a)
abbrev BuildResult := GroupBuild.Result (D.src a) D.C D.xs.get D.ys.get D.shift (D.ids a)

theorem fits (ok : D.Pass a) : D.K a ≤ D.Q := (Nat.le_add_left ..).trans ok
theorem size (ok : D.Pass a) : D.e a = D.K a := ite_eq_left (D.fits a ok)

theorem raw (ok : D.Pass a) :
    GroupSlice.records D.xs.get (D.ids a) = hashPairs a D.xs := by
  rw [GroupSlice.records, ← List.map_ofFn]
  exact (FlexBucket.pairedIDs_payload D.Q a D.xs).trans (ite_eq_left (D.fits a ok))

theorem order (ok : D.Pass a) : List.ofFn (D.ids a) = FlexBucket.stable a D.xs :=
  (FlexBucket.pairedIDs_list ..).trans (ite_eq_left (D.fits a ok))

theorem past : D.p < D.base := by
  rw [base, BucketJoint.out_eq]
  omega

end Data

variable {m n : ℕ} {D : Data m n} {a : D.Draw} {s z : Memory}

/-- The first list also supplies the original worker's input table. -/
structure Layout (D : Data m n) : Prop where
  pos : 0 < D.u
  lo : 258 ≤ D.rows
  rows : Below D.p D.rows (D.u*n)
  matrix : Below D.p D.matrix (m*n)
  first : Below D.p D.first m
  second : Below D.p D.second m
  other : Below D.p D.other (D.v*n)
  shift : Below D.p D.offset n

structure Ports (D : Data m n) (s : Memory) : Prop where
  num : s 120 = (m : ℤ)
  rank : s 121 = (n : ℤ)
  count : s 122 = (D.u : ℤ)
  countY : s 123 = (D.v : ℤ)
  h : s 124 = (D.c.h : ℤ)
  q : s 125 = (D.c.q : ℤ)
  matrix : s 126 = (D.matrix : ℤ)
  first : s 127 = (D.first : ℤ)
  second : s 128 = (D.second : ℤ)
  rows : s 129 = (D.rows : ℤ)
  other : s 130 = (D.other : ℤ)
  shift : s 131 = (D.offset : ℤ)

structure Resident (D : Data m n) (s : Memory) : Prop where
  ports : Ports D s
  matrix : TableAt s D.matrix D.C.matrix
  first : RowAt s D.first D.C.first
  second : RowAt s D.second D.C.second
  rows : TableAt s D.rows D.xs.get
  other : TableAt s D.other D.ys.get
  shift : RowAt s D.offset D.shift

/-- Initial state, with nothing required of the entire free suffix. -/
structure Input (D : Data m n) (s : Memory) : Prop where
  layout : Layout D
  resident : Resident D s
  worker : BucketDraw.Entry s D.u n D.Q D.rows D.p

theorem Input.bucket (i : Input D s) : D.Bucket s :=
  ⟨i.layout.pos,i.layout.lo,i.layout.rows.bound,i.worker,i.resident.rows⟩

theorem Layout.high (l : Layout D) : 258 ≤ D.p :=
  l.lo.trans ((Nat.le_add_right ..).trans l.rows.bound)

theorem Layout.space (l : Layout D) (a : D.Draw) :
    GroupBuild.Space (D.src a) D.u (D.e a) D.v m n := by
  have earlier : D.p ≤ (D.src a).d := D.past.le.trans (Nat.le_add_right ..)
  have lift {p k : ℕ} (b : Below D.p p k) : Below (D.src a).d p k :=
    ⟨b.high,b.bound.trans earlier⟩
  exact ⟨l.high.trans earlier, lift l.matrix, lift l.first, lift l.second, lift l.rows,
    lift l.other, lift l.shift, ⟨lt_trans (by have := l.high; omega : 256 < D.p) D.past,
      by change D.base + D.e a * 2 ≤ D.base + 2 * D.e a; rw [Nat.mul_comm]⟩⟩

theorem Resident.bounds (r : Resident D s) :
    GroupBuild.Bounds (D.width s) D.C D.xs.get D.ys.get D.shift := by
  have b := GroupBuild.read_bounds s (D.sources 0) D.u D.v m n
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
  · intro i j; rw [← r.rows i j]; exact b.rows i j
  · intro j; rw [← r.shift j]; exact b.shift j
  · intro i j; rw [← r.matrix i j]; exact b.matrix i j
  · intro j; rw [← r.first j]; exact b.first j
  · intro i j; rw [← r.other i j]; exact b.other i j
  · intro j; rw [← r.second j]; exact b.second j

theorem Ports.keep (d : Ports D s) (f : ∀ i, 120 ≤ i → i ≤ 131 → z i = s i) : Ports D z := by
  constructor <;> rw [f _ (by decide) (by decide)]
  exacts [d.num,d.rank,d.count,d.countY,d.h,d.q,d.matrix,d.first,d.second,d.rows,d.other,d.shift]

theorem Resident.keep (d : Resident D s) (l : Layout D)
    (low : ∀ i, 120 ≤ i → i ≤ 131 → z i = s i)
    (f : ∀ i, 256 < i → i < D.p → z i = s i) : Resident D z := by
  have row {p k : ℕ} {v : Fin k → ℤ} (b : Below D.p p k) (h : RowAt s p v) : RowAt z p v :=
    fun i => (f _ (by have := b.high; omega) (by have := b.bound; omega)).trans (h i)
  have table {p k j : ℕ} {A : Split.IntTable k j} (b : Below D.p p (k*j))
      (h : TableAt s p A) : TableAt z p A := by
    intro i
    exact row ⟨by have := b.high; omega, by have := b.bound; have := Edge.row_end i j; omega⟩ (h i)
  exact ⟨d.ports.keep low,table l.matrix d.matrix,row l.first d.first,row l.second d.second,
    table l.rows d.rows,table l.other d.other,row l.shift d.shift⟩

/-- The deterministic suffix needs no ID premise on *either* rejection case. -/
structure Entry (D : Data m n) (a : D.Draw) (s : Memory) : Prop where
  resident : Resident D s
  quota : s 102 = (D.Q : ℤ)
  base : s 213 = (D.base : ℤ)
  count : s 214 = (D.K a : ℤ)
  emit : s 215 = if D.K a ≤ D.Q then 1 else 0
  ids : D.Pass a → LabelMaterial.IdsAt s D.base (D.ids a)

theorem entry_of_paid {P : Program} {t y : State} {i : ℕ}
    (h : Input D t.mem) (d : D.Paid P t a y i) : Entry D a y.mem := by
  refine ⟨h.resident.keep h.layout (fun j lo hi => d.frame.saved j (by omega) (by omega))
    (fun j hi lt => d.frame.high j hi (.inl lt)), d.frame.inputs.quota,
    d.output.result.answer.1,d.output.result.count,d.output.result.flag,fun _ => ?_⟩
  exact d.output.result.ids

#print axioms Data.fits
#print axioms Data.size
#print axioms Data.raw
#print axioms Data.order
#print axioms Data.past
#print axioms Input.bucket
#print axioms Layout.high
#print axioms Ports.keep
#print axioms Resident.keep
#print axioms Layout.space
#print axioms Resident.bounds
#print axioms entry_of_paid

end CVPRelease.GroupGate
