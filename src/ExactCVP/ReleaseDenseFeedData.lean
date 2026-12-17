import ExactCVP.ReleaseGroupEngine
import ExactCVP.ReleaseOrientProgram
import ExactCVP.ReleaseScoreRAM
import ExactCVP.ReleaseTransfers

/-!
# Original dense inputs and the two static group calls

The old arrays may share any words. The extra target occupies the first
m words of the clean suffix. No pointer to that row, to its end, or to
any auxiliary table is required in scratch.
-/

namespace CVPRelease.DenseFeed
open LinftySVP.Algorithm (Memory)
open CVP.Parameters (Schedule hot)
open Spec (Basis Coeff)
open Edge (RowAt TableAt)
open CVPBase.Distance (clear denominator)

inductive Side where
  | forward
  | reverse

def Side.pick {α : Type} (o : Side) (x y : α) : α :=
  match o with
  | .forward => x
  | .reverse => y

/-- The original instance, the two occurrence lists and their physical bases. -/
structure Source (m n : ℕ) where
  c : Schedule
  B : Basis m n
  t : Fin m → ℚ
  w : Fin n → Bool
  xs : List (Coeff n)
  ys : List (Coeff n)
  X : ℕ
  Y : ℕ
  shift : ℕ
  F : ℕ
  matrix : ℕ
  target : ℕ

variable {m n : ℕ} {d : Source m n} {s z : Memory}

namespace Source
variable (d : Source m n) (o : Side)

def Dense := 2 ^ n < d.xs.length * d.ys.length * 2 ^ hot d.c n

def t₁ := o.pick d.t (fun _ => Tiny.zeroQ)
def t₂ := o.pick (fun _ => Tiny.zeroQ) d.t

def gate : GroupGate.Data m n where
  c := d.c
  C := Twice.prepare d.B d.t (d.t₁ o) (d.t₂ o)
  xs := o.pick d.xs d.ys
  ys := o.pick d.ys d.xs
  shift := ActualTags.bitLift d.w
  matrix := d.matrix
  first := o.pick d.target d.F
  second := o.pick d.F d.target
  rows := o.pick d.X d.Y
  other := o.pick d.Y d.X
  offset := d.shift
  p := d.F + m

theorem placement : Twice.Placement d.t (d.t₁ o) (d.t₂ o) := by
  cases o
  · exact Twice.Placement.left _
  · exact Twice.Placement.right _

theorem positive (h : d.Dense) : 0 < d.xs.length ∧ 0 < d.ys.length := by
  unfold Dense at h
  constructor
  · by_contra! e
    rw [Nat.eq_zero_of_le_zero e, zero_mul, zero_mul] at h
    exact Nat.not_lt_zero _ h
  · by_contra! e
    rw [Nat.eq_zero_of_le_zero e, mul_zero, zero_mul] at h
    exact Nat.not_lt_zero _ h

theorem lengths (h : d.Dense) : 0 < (d.gate o).u ∧ 0 < (d.gate o).v := by
  cases o
  · exact d.positive h
  · exact (d.positive h).symm

/-- A common binary width for both adapters. An address below F costs
at most F.size bits. The quota is the word actually returned by the split. -/
def width := m.size + n.size + d.c.q.size + d.c.h.size + d.xs.length.size +
  d.ys.length.size + d.F.size + (Meter.limit d.c n).size

end Source

/-- Half-open interval [p,p+k) in the old high memory. -/
structure Region (F p k : ℕ) : Prop where
  high : 265 ≤ p
  bound : p+k ≤ F

structure Layout (d : Source m n) : Prop where
  xs : Region d.F d.X (d.xs.length*n)
  ys : Region d.F d.Y (d.ys.length*n)
  shift : Region d.F d.shift n
  matrix : Region d.F d.matrix (m*n)
  target : Region d.F d.target m

structure Arrays (d : Source m n) (s : Memory) : Prop where
  xs : TableAt s d.X d.xs.get
  ys : TableAt s d.Y d.ys.get
  shift : RowAt s d.shift (ActualTags.bitLift d.w)
  matrix : TableAt s d.matrix (ScoreRAM.clearedX d.B d.t)
  target : RowAt s d.target (ScoreRAM.clearedV d.B d.t)

structure Words (d : Source m n) (s : Memory) : Prop where
  num : s 120 = (m : ℤ)
  rank : s 121 = (n : ℤ)
  q : s 122 = (d.c.q : ℤ)
  h : s 123 = (d.c.h : ℤ)
  countX : s 124 = (d.xs.length : ℤ)
  countY : s 125 = (d.ys.length : ℤ)
  X : s 126 = (d.X : ℤ)
  Y : s 127 = (d.Y : ℤ)
  shift : s 128 = (d.shift : ℤ)
  frontier : s 129 = (d.F : ℤ)
  matrix : s 130 = (d.matrix : ℤ)
  target : s 131 = (d.target : ℤ)
  quota : s 212 = (Meter.limit d.c n : ℤ)

structure Input (d : Source m n) (s : Memory) : Prop where
  dense : d.Dense
  layout : Layout d
  arrays : Arrays d s
  words : Words d s
  clean : Guest.Clean d.F s

theorem Layout.high (h : Layout d) : 265 ≤ d.F :=
  h.target.high.trans ((Nat.le_add_right ..).trans h.target.bound)

theorem Region.below {F p k : ℕ} (h : Region F p k) (m : ℕ) :
    GroupBuild.Below (F+m) p k :=
  ⟨lt_of_lt_of_le (by decide) h.high, h.bound.trans (Nat.le_add_right ..)⟩

theorem Layout.gate (l : Layout d) (h : d.Dense) (o : Side) :
    GroupGate.Layout (d.gate o) := by
  have free : GroupBuild.Below (d.F+m) d.F m :=
    ⟨lt_of_lt_of_le (by decide) l.high, le_rfl⟩
  have lo {p k : ℕ} (r : Region d.F p k) : 258 ≤ p := le_trans (by decide) r.high
  cases o
  · exact ⟨(d.positive h).1, lo l.xs, l.xs.below m, l.matrix.below m,
      l.target.below m, free, l.ys.below m, l.shift.below m⟩
  · exact ⟨(d.positive h).2, lo l.ys, l.ys.below m, l.matrix.below m,
      free, l.target.below m, l.xs.below m, l.shift.below m⟩

theorem Arrays.keep (a : Arrays d s) (l : Layout d)
    (same : ∀ i, 265 ≤ i → i < d.F → z i = s i) : Arrays d z := by
  have row {p k : ℕ} {x : Fin k → ℤ} (r : Region d.F p k) (h : RowAt s p x) :
      RowAt z p x := by
    intro i
    have := r.high
    have := r.bound
    exact (same _ (by omega) (by omega)).trans (h i)
  have table {p k j : ℕ} {A : Split.IntTable k j} (r : Region d.F p (k*j))
      (h : TableAt s p A) : TableAt z p A :=
    Edge.tableAt_iff_flat.mpr (row r (Edge.tableAt_iff_flat.mp h))
  exact ⟨table l.xs a.xs, table l.ys a.ys, row l.shift a.shift,
    table l.matrix a.matrix, row l.target a.target⟩

theorem zero_row (fresh : Guest.Clean d.F s) :
    RowAt s d.F (fun i : Fin m => clear (Twice.inputDen d.B d.t) ((0 : Fin m → ℚ) i)) := by
  intro i
  rw [fresh _ (Nat.le_add_right ..)]
  simp [clear]

theorem Arrays.resident (a : Arrays d s) (fresh : Guest.Clean d.F s) (o : Side)
    (p : GroupGate.Ports (d.gate o) s) : GroupGate.Resident (d.gate o) s := by
  have mat : TableAt s d.matrix (fun i j => clear (Twice.inputDen d.B d.t) (d.B i j)) := by
    rw [Twice.inputDen_eq]
    exact a.matrix
  have tgt : RowAt s d.target (fun i => clear (Twice.inputDen d.B d.t) (d.t i)) := by
    rw [Twice.inputDen_eq]
    exact a.target
  have zero := zero_row (d := d) fresh
  cases o
  · exact ⟨p, mat, tgt, zero, a.xs, a.ys, a.shift⟩
  · exact ⟨p, mat, zero, tgt, a.ys, a.xs, a.shift⟩

/-- These are the words that the traversal does not initialize in GroupBoot. -/
def Unused (i : ℕ) : Prop :=
  (136 ≤ i ∧ i ≤ 164) ∨ i = 189 ∨ (191 ≤ i ∧ i ≤ 199)

def Cleared (s : Memory) : Prop := ∀ i, Unused i → s i = 0

/-- Original data and stack anchor still available after setup. -/
structure Ready (d : Source m n) (o : Side) (s z : Memory) : Prop where
  input : GroupGate.Input (d.gate o) z
  target : z 182 = (d.target : ℤ)
  anchor : z 190 = s 190
  cleared : Cleared z
  high : ∀ i, 265 ≤ i → z i = s i
  arrays : Arrays d z
  clean : Guest.Clean d.F z

theorem Ready.fresh {o : Side} (h : Ready d o s z) : Guest.Clean (d.gate o).p z :=
  fun i hi => h.clean i ((Nat.le_add_right ..).trans hi)

theorem Ready.trueTarget {o : Side} (h : Ready d o s z) :
    RowAt z (z 182).toNat (ScoreRAM.clearedV d.B d.t) := by
  rw [h.target, Int.toNat_natCast]
  exact h.arrays.target

#print axioms Source.gate
#print axioms Source.positive
#print axioms Layout.gate
#print axioms Arrays.resident
#print axioms Ready.trueTarget
end CVPRelease.DenseFeed
