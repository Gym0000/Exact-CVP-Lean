import ExactCVP.ReleaseAuxWalk
import ExactCVP.ReleaseLinkRate
import ExactCVP.ReleaseJoinEnvelope
import ExactCVP.ReleaseHeadRate
import ExactCVP.ReleaseForestArgs
import ExactCVP.ReleaseInputBounds

/-! # Scalar polynomials for the auxiliary frame

The initial PC may be any natural number. All offsets through the end of
selection fit in twelve bits. The cursor estimate includes the chart and
the descriptor. Only lengths of addresses enter the clock.
-/

namespace CVPRelease.AuxRate

open CVP.Parameters (Cost HasRate)
open HeadRate (Poly copyPrice)

/-- The one-time reverse conversion, with a zero shear exponent. -/
def rows (b : ℕ) :=
  copyPrice 0 2 + AuxRows.polynomial b b 1 b b (b+13)

/-- Initialization after the row conversion and three register copies. -/
def publication (b : ℕ) :=
  let a := (4*b+5) + (b+13) + 8
  copyPrice (9*b) 10 + copyPrice b 2 +
    (1 + 3*a + Nat.pow (b+b+b+a+2+1) 2)*34 + copyPrice b 2

/-- One unit of the final readback, deduplication and selection clock. -/
def selection (b : ℕ) :=
  AuxFinish.poly b b b b b b (8*b+12) (b+13)

/-- Independent of all numerical replication counts. -/
def Unit (b : ℕ) := rows b + publication b + selection b

/-- One shared workspace, eight saved fields and three row areas plus
three scalar arrays per raw slot. The tree increment is separate. -/
def Extra (b : ℕ) := AuxRows.increment b b + 8 + (3*b+3)

section Certificates
open HeadRate.Poly (C X)

theorem rows_poly : Poly rows 5 := by
  have w := (X.add (C 1)).add (C 2)
  have addr := (((X.add ((C 2).mul X)).add X).add (C 5) |>.add (X.add (C 13))).add (C 9)
  have digit := (((C (1+16)).add (((w.add w).add X).add (C 1))).add addr).add (C 3)
  have base := (((((C 22).mul X).mul X).add ((C 19).mul X)).add (C (5*1))).add (C 55)
  have scan := (((((C 24).mul (X.pow 2)).add (((C 24).mul X).mul w)).add
    ((C 63).mul X)).add ((C 24).mul w)).add (C 68)
  exact (C (copyPrice 0 2)).add ((((C 1).add ((C 3).mul addr)).add (digit.pow 2)).mul
    (base.add (X.mul scan)))

theorem publication_poly : Poly publication 2 := by
  have a := ((((C 4).mul X).add (C 5)).add (X.add (C 13))).add (C 8)
  have w := ((((X.add X).add X).add a).add (C 2)).add (C 1)
  have init := (((C 1).add ((C 3).mul a)).add (w.pow 2)).mul (C 34)
  exact (((((C 9).mul X).copy 10).add (X.copy 2)).add init).add (X.copy 2)

theorem selection_poly : Poly selection 6 := by
  have last := ((C 8).mul X).add (C 12)
  have a := (((last.add (X.add (C 13))).add ((C 5).mul X)).add ((C 2).mul X)).add (C 16)
  have payload := (((C 2).mul ((((C 2).mul X).add X).add (C 1))).add X).add ((C 4).mul X)
  have u := ((((X.add (C 1)).mul X).add X).add X).add ((C 3).mul payload)
  have w := ((((u.add X).add (C 10)).add a).add (C 2)).add (C 1)
  have tick := ((C 1).add ((C 3).mul a)).add (w.pow 2)
  have distinct := (((((C 65).mul ((X.add (C 1)).mul X)).add ((C 9).mul X)).add
    ((C 8).mul X)).add (C 95)).add ((C 6).mul X)
  have dedup := (((C 12).add ((C 16).mul X)).add ((C 7).mul X)).add distinct
  have resident := ((C 23).add ((C 7).mul X)).add
    (((C 17).mul ((X.add (C 1)).mul (X.add (C 1)))).add
      ((((C 16).mul X).add ((C 5).mul X)).add (C 32)))
  exact tick.mul ((C 24).add ((C 20).add (dedup.add resident)))

theorem Unit_poly : Poly Unit 6 := (rows_poly.add publication_poly).add selection_poly

theorem Extra_poly : Poly Extra 2 :=
  ((((X.mul X).add X).add (X.mul ((C 2).add ((C 2).mul X)))).add (C 8)).add
    (((C 3).mul X).add (C 3))

end Certificates

theorem polynomial (b : ℕ) :
    Unit b ≤ Unit 1 * (b+1)^6 ∧ Extra b ≤ Extra 1 * (b+1)^2 :=
  ⟨Unit_poly.bound b, Extra_poly.bound b⟩

theorem Unit_rate {B : Cost} (hb : HasRate B 0) :
    HasRate (fun n L => Unit (B n L)) 0 := Unit_poly.rate hb

theorem Extra_rate {B : Cost} (hb : HasRate B 0) :
    HasRate (fun n L => Extra (B n L)) 0 := Extra_poly.rate hb

#print axioms Unit
#print axioms Extra
#print axioms polynomial
#print axioms Unit_rate
#print axioms Extra_rate

end CVPRelease.AuxRate
