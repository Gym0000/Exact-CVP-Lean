import ExactCVP.ReleasePeelRAMTicks

/-! # Uniform prices at arbitrary relocation

The address allowance uses bit lengths of the initial stride, depth,
row count, quota, free pointer and program counter. The dynamic endpoint
is eliminated before pricing the complete execution.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, State → CPU, Program → Image,
  run → execute, bits → mag, addressBits → addrBits

namespace CVPRelease.PeelRAM
open LayerInit (Source Valid nextSource)

open ScalarBounds (size_add size_mul)
open RouteKeysRAM.Table (bitCount bitCount_eq)

def addressRate (n j i b f c : ℕ) := n+j+i+b+f+c+15

def address (a : Source) (B pc : ℕ) :=
  addressRate (bitCount a.n) (bitCount a.j) (bitCount a.u) (bitCount B)
    (bitCount a.p) (bitCount pc)

/-- The last three parameters are the size of u, the size of N and
the common address allowance. -/
def priceBound (n j x l i g A : ℕ) := LayerJoin.unitBound n j x l i (g+1) A

def timeRate (n j x l i g A : ℕ) :=
  priceBound n j x l i g A * tickRate n j l

def priceCap (a : Source) (B pc : ℕ) :=
  priceBound a.n a.j a.table.coeffBits a.table.pathBits (bitCount a.u) (bitCount a.N)
    (address a B pc)

def timeBound (a : Source) (B pc : ℕ) :=
  (a.u+B+1)*timeRate a.n a.j a.table.coeffBits a.table.pathBits
    (bitCount a.u) (bitCount a.N) (address a B pc)

theorem address_eq (a : Source) (B pc : ℕ) :
    address a B pc = a.n.size+a.j.size+a.u.size+B.size+a.p.size+pc.size+15 := by
  simp only [address,addressRate,bitCount_eq]

theorem free_size (a : Source) (B : ℕ) :
    (firstFree a B).size ≤ a.n.size+a.j.size+a.u.size+B.size+a.p.size+10 := by
  have const : Nat.size 10 ≤ 4 := Nat.size_le.mpr (by decide)
  have n10 : (a.n+10).size ≤ a.n.size+5 := by apply size_add <;> omega
  have n4 := (Nat.size_le_size (show a.n+4 ≤ a.n+10 by omega)).trans n10
  have j1 : (a.j+1).size ≤ a.j.size+2 := by
    have : Nat.size 1 ≤ 1 := Nat.size_le.mpr (by decide)
    apply size_add <;> omega
  have hdr := size_mul j1 (le_refl a.n.size)
  have mid := size_mul (LayerInit.double_size a.u) n10
  have top := size_mul (le_refl B.size) n4
  refine (Nat.size_le_size (free_le a B)).trans ?_
  apply size_add
  · apply size_add
    · apply size_add <;> omega
    · omega
  · omega

theorem address_le (a : Source) (B pc : ℕ) :
    addrBits (max (firstFree a B) (pc+944)) ≤ address a B pc := by
  have textSize : Nat.size 944 ≤ 10 := Nat.size_le.mpr (by decide)
  have inst : (pc+944).size ≤ pc.size+11 := by apply size_add <;> omega
  rw [address_eq]
  rcases le_total (firstFree a B) (pc+944) with le | le
  · rw [max_eq_right le]
    exact inst.trans (by omega)
  · rw [max_eq_left le]
    exact (free_size a B).trans (by omega)

theorem operands_le (a : Source) (B pc : ℕ) :
    ((window a B).env (pc+944)).width ≤ LayerJoin.operandBound a.n a.j
      a.table.coeffBits a.table.pathBits a.u.size (a.N.size+1) (address a B pc) := by
  have hi := address_le a B pc
  have group := LayerInit.double_size a.N
  simp only [window,Window.env,width,LayerJoin.operandBound]
  omega

theorem unit_le (a : Source) (B pc : ℕ) :
    (window a B).unit (pc+944) ≤ priceCap a B pc := by
  rw [priceCap,bitCount_eq,bitCount_eq]
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 3 (address_le a B pc)) _)
    (Nat.pow_le_pow_left (Nat.succ_le_succ (operands_le a B pc)) 2)

theorem time_eq (a : Source) (B pc : ℕ) :
    timeBound a B pc = priceCap a B pc * tickBound a B := by
  rw [timeBound,timeRate,priceCap,tickBound,Nat.mul_left_comm]

/-- Explicit polynomial in the numerical stride and depth, two payload
widths, and the bit lengths of u, N and addresses. -/
theorem time_formula (n j x l i g A : ℕ) :
    timeRate n j x l i g A =
      (1 + 3*A + (x+n+j+((j+2)*n+l)+16+i+(g+1)+A+3)^2) *
      ((j+2)*(36 + (32 + 6*((j+2)*n) + 7*l +
        (n*(12*n+28)+6*j+31+9*n+6*(j+1)+57+3) + 65*((j+2)*n+l) + (100+13*n)))) := by
  simp only [timeRate,priceBound,LayerJoin.unitBound,LayerJoin.operandBound,RouteKeysRAM.payload,
    tickRate,rowRate,LayerJoin.stepRate,RouteKeysRAM.levelBound,RouteKeysRAM.rowBound,Nat.pow_eq]

variable {a : Source} {B k : ℕ} {P : Image} {s z : CPU}

theorem time_actual (r : Physical P a B s z k) :
    z.time ≤ s.time + priceCap a B s.pc *
      ((2*a.u+(answer a B).length+a.j+1)*rowRate a.n a.j a.table.pathBits) :=
  r.returned.span.time.trans
    (Nat.add_le_add_left (Nat.mul_le_mul (unit_le ..) r.ticks_actual) _)

theorem time_le (r : Physical P a B s z k) : z.time ≤ s.time + timeBound a B s.pc := by
  rw [time_eq]
  exact r.returned.span.time.trans (Nat.add_le_add_left (Nat.mul_le_mul (unit_le ..) r.ticks) _)

theorem operands (r : Physical P a B s z k) :
    LinftySVP.Algorithm.LinkedBounds.PrefixBounds P s k (firstFree a B)
      (LayerJoin.operandBound a.n a.j a.table.coeffBits a.table.pathBits
        a.u.size (a.N.size+1) (address a B s.pc)) :=
  r.returned.span.prefix.mono le_rfl (operands_le ..)

theorem resources (r : Physical P a B s z k) : LayerInit.Resources P s k (timeBound a B s.pc) :=
  LayerInit.resources r.returned.span.run (time_le r)

#print axioms address
#print axioms timeRate
#print axioms timeBound
#print axioms time_formula
#print axioms time_actual
#print axioms time_le
#print axioms resources

end CVPRelease.PeelRAM
