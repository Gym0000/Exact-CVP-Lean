import ExactCVP.ReleaseVacantRateTree

/-! # Zero rate of the polynomial multiplying the physical work count -/

namespace CVPRelease.VacantRate
open CVP.Parameters (Cost HasRate)
open LinkRate (const_rate scale_rate mul_zero_rate)

/-- One positive jump, including the binary destination and operand. -/
def jumpUnit (b : ℕ) := 9 + width b + width b

/-- The cubic initializer also covers entry one instruction after a branch. -/
def setupUnit (b : ℕ) := 139904 * Nat.pow (scale b + scale b) 3

/-- Each iteration can use two jumps. The constant term covers initialization,
the two exit instructions and an optional enclosing branch and return. -/
def Unit (b : ℕ) := treeUnit b + setupUnit b + 4*jumpUnit b

variable {B : Cost}

theorem power_rate (h : HasRate B 0) (k : ℕ) :
    HasRate (fun n L => Nat.pow (B n L) k) 0 := by
  induction k with
  | zero => exact const_rate 1
  | succ _ ih => exact mul_zero_rate ih h

theorem depth_rate (h : HasRate B 0) : HasRate (fun n L => depth (B n L)) 0 :=
  mul_zero_rate (scale_rate 24 (scale_rate 2 h)) h

theorem stride_rate (h : HasRate B 0) : HasRate (fun n L => stride (B n L)) 0 :=
  let step := (depth_rate h).add (const_rate 1)
  mul_zero_rate step ((scale_rate 2 step).add (const_rate 1))

theorem width_rate (h : HasRate B 0) : HasRate (fun n L => width (B n L)) 0 :=
  scale_rate 100 (scale_rate_zero h)

private theorem direct_rate {A : Cost} (w : HasRate B 0) (a : HasRate A 0) :
    HasRate (fun n L => 1+3*A n L+Nat.pow (B n L+A n L+3) 2) 0 :=
  ((const_rate 1).add (scale_rate 3 a)).add (power_rate ((w.add a).add (const_rate 3)) 2)

/-- A separate rate certificate for the tree body, before loop overhead.
The products follow the terms of `EmptyTree.polynomial` in execution order. -/
theorem treeUnit_rate (h : HasRate B 0) : HasRate (fun n L => treeUnit (B n L)) 0 := by
  have n := scale_rate 16 h
  have j := depth_rate h
  have L := stride_rate h
  have w := width_rate h
  have j1 := j.add (const_rate 1)
  have j2 := j.add (const_rate 2)
  have group := scale_rate 2 j1
  have drawAddr := (((w.add w).add (scale_rate 2 n)).add (const_rate 8))
  have drawSteps := (((scale_rate 30 (mul_zero_rate n n)).add (scale_rate 19 n)).add
    (scale_rate 5 j)).add (const_rate 59)
  have drawPrice := mul_zero_rate (direct_rate (j1.add (const_rate 16)) drawAddr) drawSteps
  have routes := ((const_rate 42).add (scale_rate 6 group)).add
    ((const_rate 15).add (mul_zero_rate j1 ((scale_rate 17 group).add (const_rate 21))))
  have address := ((((w.add w).add w).add L).add (const_rate 3))
  have direct := direct_rate w w
  have prep := ((mul_zero_rate direct (const_rate 8)).add drawPrice).add
    (mul_zero_rate direct (const_rate 19))
  have matrix := mul_zero_rate j2 n
  have inner := ((((((mul_zero_rate n ((scale_rate 12 n).add (const_rate 28))).add
    (scale_rate 6 j)).add (const_rate 31)).add (scale_rate 9 n)).add
    (scale_rate 6 j1)).add (const_rate 57)).add (const_rate 3)
  have pass := ((((const_rate 32).add (scale_rate 6 matrix)).add (scale_rate 7 L)).add
    inner).add (scale_rate 65 (matrix.add L))
  have steps := mul_zero_rate j2 ((const_rate 36).add
    (pass.add ((const_rate 100).add (scale_rate 13 n))))
  have rootWidth := ((((((const_rate 0).add n).add j).add (matrix.add L)).add
    (const_rate 16)).add w).add ((group.add (const_rate 1)).add (const_rate 1))
  have root := mul_zero_rate (direct_rate rootWidth w) steps
  have rows := (scale_rate 8 n).add (const_rate 13)
  have copy := mul_zero_rate (direct_rate (((const_rate 0).add w).add w) w) rows
  have reg := (const_rate 28).add (power_rate ((w.add w).add (const_rate 12)) 2)
  have fixed := (((const_rate 8).add drawSteps).add (const_rate 19)).add routes
  have tree := ((((fixed.add steps).add prep).add
    (mul_zero_rate (direct_rate L address) routes)).add root)
  exact (tree.add (rows.add copy)).add ((const_rate 4).add (mul_zero_rate reg (const_rate 4)))

theorem jumpUnit_rate (h : HasRate B 0) : HasRate (fun n L => jumpUnit (B n L)) 0 :=
  ((const_rate 9).add (width_rate h)).add (width_rate h)

theorem setupUnit_rate (h : HasRate B 0) : HasRate (fun n L => setupUnit (B n L)) 0 :=
  scale_rate 139904 (power_rate ((scale_rate_zero h).add (scale_rate_zero h)) 3)

theorem Unit_rate (h : HasRate B 0) : HasRate (fun n L => Unit (B n L)) 0 :=
  ((treeUnit_rate h).add (setupUnit_rate h)).add (scale_rate 4 (jumpUnit_rate h))

#print axioms jumpUnit
#print axioms setupUnit
#print axioms Unit
#print axioms treeUnit_rate
#print axioms Unit_rate
end CVPRelease.VacantRate
