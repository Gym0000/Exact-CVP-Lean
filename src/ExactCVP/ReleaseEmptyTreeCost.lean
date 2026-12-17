import ExactCVP.ReleaseEmptyTreeRestart

/-! # One charge for all returns

The factor outside the polynomial counts arrivals and quota exactly once.
The polynomial uses the widths of addresses, old counters and code offsets.
-/

namespace CVPRelease.EmptyTree
open LinftySVP.Algorithm (Memory Program State run run_add bits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP CVP.BinaryFiber CVP.IntegerAveraging
open FlagImage (Stage Local)
open CVPRelease.Flow (Exit Segment)
open Guest (Clean)

namespace Args
variable (a : Args)

def units := a.u+a.B+1
def treeRate (len pc : ℕ) :=
  (8+MatrixDraw.stepBound a.n a.j+19) + RouteBatch.tickRate a.j +
    PeelRAM.tickRate a.n a.j a.stride + a.prepTime pc +
    RouteBatch.timeRate a.j (a.address len) + a.peelRate pc

def extraRate (pc : ℕ) := (8*a.n+13)+a.copyRate pc
def treeCharge (len pc : ℕ) := a.units*a.treeRate len pc
def appendCharge (len pc : ℕ) := a.units*(a.treeRate len pc+a.extraRate pc)
def rate (len pc : ℕ) := a.treeRate len pc+a.extraRate pc+(4+a.restartTime)
def charge (len pc : ℕ) := a.units*a.rate len pc

theorem pos : 0 < a.units := Nat.succ_pos _

theorem tree_bound (len pc : ℕ) :
    a.fixed + a.peelTicks + a.treeTime len pc ≤ a.treeCharge len pc := by
  have rows : a.u+1 ≤ a.units := by unfold units; omega
  have prep : a.prepTicks ≤ 8+MatrixDraw.stepBound a.n a.j+19 :=
    Nat.add_le_add_right (Nat.add_le_add_left (MatrixDraw.ticks_le a.draw) _) _
  have f := prep.trans (Nat.le_mul_of_pos_left _ a.pos)
  have t := Nat.le_mul_of_pos_left (a.prepTime pc) a.pos
  have i := a.route_le.trans (Nat.mul_le_mul_right _ rows)
  have u := Nat.mul_le_mul_right (RouteBatch.timeRate a.j (a.address len)) rows
  rw [treeCharge,treeRate,Nat.mul_add a.units,Nat.mul_add a.units,Nat.mul_add a.units,
    Nat.mul_add a.units,Nat.mul_add a.units]
  unfold treeTime fixed peelTicks units at *
  omega

theorem tree_append (len pc : ℕ) (x : a.Label) :
    a.treeCharge len pc + a.copyTicks x + (a.B+1)*a.copyRate pc ≤ a.appendCharge len pc := by
  have rows : a.B+1 ≤ a.units := by unfold units; omega
  rw [appendCharge,Nat.mul_add,extraRate,Nat.mul_add a.units (8*a.n+13),Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.add_le_add
    ((a.copy_le x).trans (Nat.mul_le_mul_right _ rows)) (Nat.mul_le_mul_right _ rows)) _

theorem append_bound (len pc : ℕ) :
    a.appendCharge len pc + (4+a.restartTime) ≤ a.charge len pc := by
  rw [charge,rate,Nat.mul_add]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ a.pos) _

theorem tree_total (len pc : ℕ) (x : a.Label) :
    a.fixed + a.peelTicks + a.treeTime len pc + a.copyTicks x +
      (a.B+1)*a.copyRate pc + (4+a.restartTime) ≤ a.charge len pc :=
  (Nat.add_le_add_right ((Nat.add_le_add_right (Nat.add_le_add_right (a.tree_bound len pc) _)
    _).trans (a.tree_append len pc x)) _).trans (a.append_bound len pc)

end Args

/-- Scalar polynomial for the rate. The arguments after n, j and L
are bit widths. L is the per-arrival route length. -/
def polynomial (n j L W p pc drawPC endPC host lo hi old left batch peel free : ℕ) :=
  let reg (w : ℕ) := 28+Nat.pow (w+12) 2
  let direct (b : ℕ) := 1+3*b+Nat.pow (W+b+3) 2
  let drawAddr := p+drawPC+2*n+8
  let drawSteps := 30*(n*n)+19*n+5*j+59
  let drawPrice := (1+3*drawAddr+Nat.pow (j+1+16+drawAddr+3) 2)*drawSteps
  let routes := 42+6*(2*(j+1)) + (15+(j+1)*(17*(2*(j+1))+21))
  let address := batch+lo+host+L+3
  let prep := direct pc*8+drawPrice+direct endPC*19
  let use := (j+2)*(36+(32+6*((j+2)*n)+7*L+
    (n*(12*n+28)+6*j+31+9*n+6*(j+1)+57+3)+65*((j+2)*n+L)+(100+13*n)))
  let root := (1+3*peel+Nat.pow (0+n+j+((j+2)*n+L)+16+lo+(2*(j+1)+1+1)+peel+3) 2)*use
  let copy := (1+3*hi+Nat.pow (0+old+left+hi+3) 2)*(8*n+13)
  ((8+drawSteps+19)+routes+use+prep+(1+3*address+Nat.pow (L+address+3) 2)*routes+root) +
    ((8*n+13)+copy) + (4+reg (W+free)*4)

theorem formula (a : Args) (len pc : ℕ) :
    a.charge len pc = (a.u+a.B+1)*polynomial a.n a.j ((a.j+1)*(2*(a.j+1)+1))
      a.width a.p.size (max a.window.hi (pc+8)).size (pc+8).size
      (max a.window.hi (pc+135)).size len.size a.u.size (a.peelAddress (pc+1167))
      a.old.size a.left.size a.stop.size (a.peelAddress (pc+135+88)) (a.peelAddress 0) := by
  rw [← a.stride_eq]
  simp only [Args.charge,Args.rate,Args.treeRate,Args.extraRate,Args.prepTime,Args.peelRate,
    Args.copyRate,Args.address,RouteKeysRAM.Table.bitCount_eq,PeelRAM.time_formula,
    RouteBatch.time_formula,ZeroMarks.rate,ScalarBounds.bits_eq_size,Front.groupBits]
  unfold polynomial
  dsimp only
  rw [a.stride_eq]
  rfl

/-- No dependence whatsoever on the accumulated rows except for the
binary length of their count. -/
theorem counter_width (a : Args) (len pc k : ℕ) (h : k.size = a.old.size) :
    ({a with old := k} : Args).charge len pc = a.charge len pc := by
  have w : ({a with old := k} : Args).width = a.width := by
    simp only [Args.width,RouteKeysRAM.Table.bitCount_eq,h]
    rfl
  rw [formula,formula,w]
  change a.units*polynomial a.n a.j ((a.j+1)*(2*(a.j+1)+1))
    a.width a.p.size (max a.window.hi (pc+8)).size (pc+8).size
    (max a.window.hi (pc+135)).size len.size a.u.size (a.peelAddress (pc+1167))
    k.size a.left.size a.stop.size (a.peelAddress (pc+135+88)) (a.peelAddress 0) = _
  rw [h]
  rfl

#print axioms Args.charge
#print axioms polynomial
#print axioms formula
#print axioms counter_width
end CVPRelease.EmptyTree
