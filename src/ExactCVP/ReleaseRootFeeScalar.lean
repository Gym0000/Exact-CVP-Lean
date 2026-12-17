import ExactCVP.ReleaseRootFeeSpace

/-! # Charging the reload and both real consumers at their physical PCs -/

namespace CVPRelease.RootFee

open RootReturn (Data Back)
open Spec (Coeff cvpBits)
open LinftySVP.Algorithm (bits State)
open FinishRate (size_add size_self rowWidth)

variable {m n H B F pc w : ℕ} {D : Data m n} {raw : List (Coeff n)}

/-- Binary placement parameters. A physical return needs only the bounds
on the incoming cursor and entry PC to establish all eight inequalities. -/
structure Ports (D : Data m n) (H B F pc w : ℕ) : Prop where
  descriptor : H.size ≤ w
  roots : B.size ≤ w
  free : F.size ≤ w
  entry : pc.size ≤ w
  source : D.fields.size ≤ w
  matrix : D.matrix.size ≤ w
  target : D.target.size ≤ w
  moves : D.moves.size ≤ w

theorem ports_of_back {s : State} (h : Back D H B F raw s) (f : F.size ≤ w) (p : s.pc.size ≤ w) :
    Ports D H B F s.pc w := by
  have b : B ≤ F := (Nat.le_add_right ..).trans h.used
  have a : H ≤ F := (Nat.le_add_right ..).trans h.high
  have small : ∀ i ≤ H, i.size ≤ w :=
    fun _ hi => (Nat.size_le_size (hi.trans a)).trans f
  have src := h.stored.inputs
  exact ⟨small _ le_rfl,(Nat.size_le_size b).trans f,f,p,
    small _ ((Nat.le_add_right ..).trans src.fieldsEnd),
    small _ ((Nat.le_add_right ..).trans src.matrixEnd),
    small _ ((Nat.le_add_right ..).trans src.targetEnd),
    small _ ((Nat.le_add_right ..).trans src.movesEnd)⟩

/-- All occurrence counts and transmitted words enter this test in
binary. Signed input arrays are measured before any correction. -/
structure Widths (D : Data m n) (H B F : ℕ) (raw : List (Coeff n)) (pc w : ℕ) : Prop where
  ports : Ports D H B F pc w
  rows : m ≤ w
  cols : n ≤ w
  wire : (cvpBits D.A D.t).length ≤ w
  roots : rowWidth raw ≤ w
  moves : rowWidth D.us ≤ w
  R : raw.length.size ≤ w
  K : D.us.length.size ≤ w
  a : D.a.size ≤ w
  d : D.d.size ≤ w
  x : D.x.size ≤ w
  y : D.y.size ≤ w
  b : D.b.natAbs.size ≤ w
  q : D.q.natAbs.size ≤ w
  cap : (call D B F raw pc).cap.size ≤ w

def reloadUnit (w : ℕ) := (1 + 3*(w+5) + Nat.pow (17*w+(w+5)+3) 2)*46

def refreshUnit (w : ℕ) := (28 + Nat.pow (4*w+12) 2)*5

/-- Upper bound on the per-row suffix price at pc + 46 + 795. -/
def pickUnit (w : ℕ) :=
  80*(w+1)*(w+1)*(1 + 3*(20*w+49) + Nat.pow (35*w+67) 2)

/-- M pays for the product of the three counters, R for the raw list. -/
def hotFee (M w : ℕ) := reloadUnit w + M * FuelRate.unit (w+9)
def coldFee (M R w : ℕ) := hotFee M w + refreshUnit w + (R+1)*pickUnit w

namespace Widths

variable (h : Widths D H B F raw pc w)
include h

theorem coords : CorrBatch.inputWidth raw D.us ≤ w :=
  (FinishRate.inputWidth_eq ..).trans_le (max_le h.roots h.moves)

theorem load : D.loadWidth B raw.length F ≤ 17*w := by
  have hm := (size_self m).trans h.rows
  have hn := (size_self n).trans h.cols
  have he := (Twice.denominator_bits D.A D.t).trans h.wire
  have cast (i : ℕ) : bits (i:ℤ) = i.size := rfl
  have sign (i : ℤ) : bits i = i.natAbs.size := rfl
  obtain ⟨⟨_,_,_,_,_,_,_,_⟩,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := h
  simp only [Data.loadWidth,Data.width,Data.words,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,cast,sign]
  omega

theorem reload : RootReturn.fee H (D.loadWidth B raw.length F) ≤ reloadUnit w := by
  apply RootReturn.charge_mono (B := w+5) h.load
  change (H+14).size ≤ w+5
  have t : (H+14).size ≤ max H.size 4 + 1 := size_add H 14
  have := h.ports.descriptor
  omega

theorem small : FuelRate.Small (call D B F raw pc) (w+9) := by
  have shift : (pc+46+107).size ≤ w+9 := by
    rw [Nat.add_assoc]
    change (pc+153).size ≤ w+9
    have t : (pc+153).size ≤ max pc.size 8 + 1 := size_add pc 153
    have := h.ports.entry
    omega
  have lift {i : ℕ} (a : i ≤ w) : i ≤ w+9 := a.trans (Nat.le_add_right ..)
  exact ⟨⟨lift h.rows,lift h.cols,lift h.wire,lift h.coords,lift h.R,lift h.K,
    lift h.ports.free,lift h.cap,lift h.a,lift h.d,lift h.b,lift h.q,shift⟩,
    lift h.ports.source,lift h.x,lift h.y⟩

theorem digits : D.digits B F raw ≤ 2*w+1 := by
  have e := (CorrPass.displacement_size (call D B F raw pc).cap).trans (Nat.succ_le_succ h.cap)
  change max (2*(cvpBits D.A D.t).length)
    (CorrBatch.inputWidth raw D.us + (2*(call D B F raw pc).cap+1).size) ≤ _
  have := h.wire
  have := h.coords
  omega

theorem refresh :
    Transfers.price DirectPick.links
      (m.size + n.size + D.matrix.size + D.target.size) ≤ refreshUnit w := by
  change (28 + (m.size + n.size + D.matrix.size + D.target.size + 12)^2)*5 ≤ _
  have hm := (size_self m).trans h.rows
  have hn := (size_self n).trans h.cols
  have := h.ports.matrix
  have := h.ports.target
  unfold refreshUnit
  rw [Nat.pow_eq]
  gcongr
  omega

theorem address :
    DirectPick.frontierBits (D.plan B F) m n D.us.length raw.length +
      raw.length.size + n.size + (pc+46+795).size + 9 ≤ 20*w+49 := by
  have shift : (pc+46+795).size ≤ w+11 := by
    rw [Nat.add_assoc]
    change (pc+841).size ≤ w+11
    have t : (pc+841).size ≤ max pc.size 10 + 1 := size_add pc 841
    have := h.ports.entry
    omega
  have hm := (size_self m).trans h.rows
  have hn := (size_self n).trans h.cols
  have := h.cols
  have := h.ports.free
  have := h.R
  have := h.K
  simp only [DirectPick.frontierBits,CorrSpace.addressBudget,Data.plan,Nat.size_zero]
  omega

theorem picker :
    DirectPick.perRow (D.plan B F) m n D.us.length raw.length
      (D.digits B F raw) (pc+46+795) ≤ pickUnit w := by
  have hm := (size_self m).trans h.rows
  have hn := (size_self n).trans h.cols
  have := h.R
  have := h.digits
  have := h.address
  have := h.rows
  have := h.cols
  simp only [DirectPick.perRow,DirectPick.width,pickUnit,Nat.pow_eq]
  apply Nat.mul_le_mul (by gcongr)
  apply Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ h.address) _)
  apply Nat.pow_le_pow_left
  omega

theorem hot {M : ℕ} (mass : (call D B F raw pc).weight ≤ M) :
    D.hotCost B F raw H pc ≤ hotFee M w :=
  Nat.add_le_add h.reload (h.small.price.trans (Nat.mul_le_mul_right _ mass))

theorem cold {M R : ℕ} (mass : (call D B F raw pc).weight ≤ M) (len : raw.length ≤ R) :
    D.coldCost B F raw H pc ≤ coldFee M R w := by
  rw [Data.coldCost,Data.coldFee,DirectPick.coldBudget,← Nat.add_assoc,← Nat.add_assoc]
  exact Nat.add_le_add (Nat.add_le_add (h.hot mass) h.refresh)
    (Nat.mul_le_mul (Nat.succ_le_succ len) h.picker)

end Widths

/-- Unconditional scalar comparison, with no numerical bound on the
incoming addresses or unobserved values in the register bank. -/
theorem scalar (h : Widths D H B F raw pc w) :
    let M := FinishRate.count raw.length D.us.length (call D B F raw pc).cap
    let site := D.site B F raw
    D.hotCost B F raw H pc ≤ hotFee M w ∧
    D.coldCost B F raw H pc ≤ coldFee M raw.length w ∧
    D.digits B F raw ≤ 2*w+1 ∧
    site.free - F ≤ reserve m n raw.length D.us.length ∧
    DirectPick.finish site (D.out raw).length n - F ≤ reserve m n raw.length D.us.length := by
  intro M site
  obtain ⟨_,_,_,le,hi⟩ := increments D B F raw
  exact ⟨h.hot le_rfl,h.cold le_rfl le_rfl,h.digits,le.trans hi,hi⟩

#print axioms reloadUnit
#print axioms FuelRate.unit
#print axioms pickUnit
#print axioms hotFee
#print axioms coldFee
#print axioms ports_of_back
#print axioms scalar

end CVPRelease.RootFee
