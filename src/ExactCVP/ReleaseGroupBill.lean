import ExactCVP.ReleaseGroupWidth
import ExactCVP.ReleaseRectEnvelope
import ExactCVP.ReleaseRectKeep

/-! # Input-only numerical parameters for the next ZWT call -/
namespace CVPRelease.GroupVisit
open LinftySVP.Algorithm (Program State Memory bits)
open GroupGate (Data)
open GroupState (Store Room)
open GroupEngine (Budget)
open Spec (Basis Coeff)
open Twice (selectPairs keepRows)
open RectEnvelope (Counts Unit capacity)
open RectSetup (rectangle)
open CVP.Parameters (block)

variable {m n : ℕ}

abbrev pairs (D : Data m n) (a : D.Draw) (d : Coeff n) := selectPairs (raw D a) d
abbrev mid (D : Data m n) (a : D.Draw) (d : Coeff n) :=
  (keepRows (D.C.midRow D.shift) (pairs D a d)).length
abbrev diff (D : Data m n) (a : D.Draw) (d : Coeff n) :=
  (keepRows D.C.diffRow (pairs D a d)).length

abbrev arrays (D : Data m n) (a : D.Draw) (d : Coeff n) :=
  RecoverRows.Arrays n (mid D a d) (diff D a d) D.u

def increment (D : Data m n) (w : ℕ) := cells D + capacity D.c n m w w

def tileRate (D : Data m n) (Z : Program) (K w pc : ℕ) (b : Budget) :=
  Unit D.c K Z n m w w (pc+200).size (D.p+b.growth+66).size

def overhead (D : Data m n) (b : Budget) :=
  RectKeep.extra (saveWidth D b) (D.p+b.growth).size

variable {D : Data m n} {a : D.Draw} {A : Basis m n} {t t₁ t₂ : Fin m → ℚ}
    {s z q : State} {P Z : Program} {x : Option (Coeff n)} {b : Budget}
    {step j f c i target w bill K : ℕ} {ds : List (Coeff n)} {d : Coeff n}

theorem counts (ok : D.Pass a) (d : Coeff n) :
    Counts D.c n (mid D a d) (diff D a d) D.v D.u := by
  have sum : D.u + D.v + D.K a ≤ D.Q := ok
  exact ⟨(GroupCredit.count_le _ _ _).trans (D.fits a ok),
    (GroupCredit.count_le _ _ _).trans (D.fits a ok),
    Nat.le_of_add_left_le (Nat.le_of_add_right_le sum),
    Nat.le_of_add_right_le (Nat.le_of_add_right_le sum)⟩

theorem Source.signed (src : Source D A t t₁ t₂ s b target w) : D.C.Bounded w :=
  ⟨src.fit.matrix,src.fit.first,src.fit.second⟩

theorem Forward.inputs (go : Forward D a z q f c d bill)
    (src : Source D A t t₁ t₂ s b target w)
    (h : Store D a P s A t b step ds c x z.mem j f)
    {hp : 0 < (pairs D a d).length} {X : arrays D a d}
    (input : RectSetup.Raw (plan D a f d) D.C X
      (rectangle D.C D.shift (pairs D a d) D.ys hp src.positive) D.shift q.mem) :
    RecoverRows.Width X (rectangle D.C D.shift (pairs D a d) D.ys hp src.positive) D.shift w := by
  refine ⟨?_,src.fit.other,src.fit.shift⟩
  intro i j
  have present := input.data.coeff i j
  change q.mem (D.rows+i.val*n+j.val) = X.X i j at present
  have bound := src.input.layout.rows.bound
  have room := src.high.1
  have mul := Nat.mul_le_mul_right n i.isLt
  rw [Nat.succ_mul] at mul
  have lo : 265 ≤ D.rows+i.val*n+j.val := by omega
  have hi : D.rows+i.val*n+j.val < D.p := by omega
  rw [← present,go.prior _ (by omega) (hi.trans_le h.free),h.older _ lo hi,
    src.input.resident.rows i j]
  exact src.fit.rows i j

theorem Forward.cost (go : Forward D a z q f c d bill)
    (src : Source D A t t₁ t₂ s b target w)
    (h : Store D a P s A t b step (d::ds) c x z.mem j f)
    (r : Room D b step) (cover : cells D ≤ step)
    {hp : 0 < (pairs D a d).length} {X : arrays D a d}
    (input : RectSetup.Raw (plan D a f d) D.C X
      (rectangle D.C D.shift (pairs D a d) D.ys hp src.positive) D.shift q.mem)
    (Z : Program) (K : ℕ) :
    let R := rectangle D.C D.shift (pairs D a d) D.ys hp src.positive
    let charge := OnlineLimit.debit A t t₁ t₂ D.c D.shift D.v (raw D a) d
    RectKeep.bill D.c K Z q.pc (plan D a f d) D.C X R D.shift (saveWidth D b) ≤
      (1+charge)*tileRate D Z K w q.pc b + overhead D b := by
  intro R charge
  have bound : (plan D a f d).free ≤ D.p+b.growth := (end_eq ..).le.trans (enough h r cover)
  have ptr : (RectKeep.shifted (plan D a f d)).free.size ≤
      RectEnvelope.cursorBits D.c n m w w (D.p+b.growth+66).size := by
    rw [RectEnvelope.cursorBits_eq]
    exact (Nat.size_le_size (Nat.add_le_add_right bound 66)).trans (by omega)
  have cost := RectEnvelope.limit_le (counts h.accepted d) src.signed
    (go.inputs src h input) input.represents (le_refl (q.pc+200).size) ptr K Z
  have eq : charge = Meter.tile D.c n * TileCount.volume n D.v (mid D a d,diff D a d) := by
    unfold mid diff
    rw [src.scale]
    rfl
  rw [RectKeep.bill,eq]
  apply Nat.add_le_add cost
  unfold overhead RectKeep.extra
  have := Nat.size_le_size bound
  omega

#print axioms counts
#print axioms Source.signed
#print axioms Forward.inputs
#print axioms Forward.cost
end CVPRelease.GroupVisit
