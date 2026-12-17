import ExactCVP.ReleaseLeafPortsCost

/-! # The request, concrete tape length and layout of the reusable space -/

namespace CVPRelease.LeafPorts

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open EndLeaf (Request)

variable {d r D c k pc : ℕ} {q : Request d r D c} {a : Bases} {m u : Memory}
    {s z : State} {P : Program}

def mass (q : Request d r D c) := Suffix.total q.base.leaf.tab
def stride (q : Request d r D c) := ScalarBounds.tapeBound q.base.leaf.w q.base.leaf.p

def params (q : Request d r D c) (a : Bases) (k : ℕ) : Params :=
  ⟨a, q.xs.length, 15*d+r, c, q.nOrig, stride q, k⟩

theorem mass_pos (hq : 0 < q.Q) : 0 < mass q :=
  q.base.leaf.positive (q.base.variance_pos hq)

theorem count_eq (q : Request d r D c) :
    q.reader.count = (q.nOrig^3+2) * Nat.clog 2 (mass q) + c * stride q :=
  q.length.symm

theorem length_eq (q : Request d r D c) (a : Bases) (k : ℕ) :
    (params q a k).length (mass q) = q.reader.count :=
  q.length

def bases (q : Request d r D c) (a : Bases) : PickRow.Bases :=
  ⟨a.sums, a.table, a.free, a.free + q.reader.count, a.rows, a.qs⟩

def dest (q : Request d r D c) (a : Bases) := a.free + q.reader.count + (15*d+r)

/-- The PC is the entry of the preparation. The batch starts at offset 35.
The two field widths index proofs and are never computed by the text. -/
def job (q : Request d r D c) (a : Bases) (k pc : ℕ) : LeafBatch.Job d r D c :=
  ⟨q, bases q a, a.mat, dest q a, k, EndLeaf.fieldWidth q.base,
    EndLeaf.childWidth q.base, pc+35⟩

/-- The order and spacing of the read-only arrays is immaterial.
All their ends are at most the first free address, including empty arrays. -/
structure Layout (q : Request d r D c) (a : Bases) : Prop where
  free : 257 < a.free
  sumsHigh : 256 < a.sums
  tableHigh : 256 < a.table
  rowsHigh : 256 < a.rows
  qsHigh : 256 < a.qs
  matHigh : 256 < a.mat
  sums : a.sums + q.xs.length ≤ a.free
  records : a.table + q.xs.length * (15*d+r-c) ≤ a.free
  rows : a.rows + c * (2+2*(15*d+r)) ≤ a.free
  pairs : a.qs + 2*c ≤ a.free
  matrix : a.mat + (15*d+r)*(15*d+r) ≤ a.free

theorem Layout.fit (b : Layout q a) (k : ℕ) : (params q a k).Fit :=
  ⟨b.free,b.sumsHigh,b.sums,(Nat.le_add_right ..).trans b.records,
    (Nat.le_add_right ..).trans b.rows,(Nat.le_add_right ..).trans b.matrix⟩

theorem Layout.separate (b : Layout q a) {v : ℕ} (above : a.free + q.reader.count ≤ v) :
    PickRow.Separated q.base.leaf { bases q a with vec := v } := by
  have high := b.free
  have sep {l n : ℕ} (fit : l+n ≤ a.free) :
      Disjoint (rg v (15*d+r)) (rg l n) :=
    apart_disjoint (.inr (fit.trans ((Nat.le_add_right ..).trans above)))
  refine ⟨b.sumsHigh,b.tableHigh,b.free,show 256 < v by omega,b.rowsHigh,b.qsHigh,
    sep b.sums,sep b.records,?_,sep b.rows,sep b.pairs⟩
  rw [q.length]
  exact apart_disjoint (.inr above)

theorem Layout.batch (b : Layout q a) (k pc : ℕ) : (job q a k pc).Layout := by
  have free : a.free ≤ dest q a := (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  have vec : a.free ≤ (bases q a).vec := Nat.le_add_right ..
  have sep {l n : ℕ} (fit : l+n ≤ a.free) :
      Disjoint (rg a.free q.reader.count) (rg l n) := apart_disjoint (.inr fit)
  exact ⟨⟨⟨b.separate le_rfl,b.separate (Nat.le_add_right ..),b.matHigh,
    apart_disjoint (.inr (b.matrix.trans vec)),apart_disjoint (.inr (b.matrix.trans free)),
    apart_disjoint (.inl le_rfl)⟩,sep b.sums,sep b.records,sep b.rows,sep b.pairs,sep b.matrix⟩,
    b.sums.trans free,b.records.trans free,b.rows.trans free,b.pairs.trans free,
    Nat.le_add_right ..,b.matrix.trans free,le_rfl⟩

theorem Layout.valid (b : Layout q a) (full : LinearIndependent ℚ q.A.col)
    (hq : 0 < q.Q) (hn : 0 < q.nOrig) (k pc : ℕ) : (job q a k pc).Valid :=
  ⟨b.batch k pc,hq,hn,EndLeaf.childWidth_iff.mp le_rfl,EndLeaf.chart full hq⟩

/-- The only space before the first output is one tape and one vector.
The returning cursor adds one full record for each mark. -/
theorem reservation (q : Request d r D c) (a : Bases) (k pc : ℕ) :
    (job q a k pc).a.src = a.free ∧ (job q a k pc).a.vec = a.free + q.reader.count ∧
    (job q a k pc).dst = a.free + q.reader.count + (15*d+r) ∧
    (job q a k pc).stop = a.free + q.reader.count + (15*d+r) + k*(15*d+r) :=
  ⟨rfl,rfl,rfl,rfl⟩

#print axioms count_eq
#print axioms length_eq
#print axioms Layout.batch
#print axioms Layout.valid
#print axioms reservation

end CVPRelease.LeafPorts
