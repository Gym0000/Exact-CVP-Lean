import ExactCVP.ReleaseLayerInitAccess

/-!
# Address and price bounds for the setup

All arguments of the unit price are bit lengths. In particular, changing
the root quota can affect the price only through its size. Neither a
coefficient width nor a route width occurs in the setup price.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open LinftySVP.Algorithm renaming Memory → Mem, State → CPU, Program → Image,
  run → execute, addressBits → addrBits

namespace CVPRelease.LayerInit
open ScalarBounds (size_add size_mul)

/-- Arguments in order are the bit lengths of d, m, u, capacity,
the initial free pointer and the initial PC. -/
def addressBound (d m i b f pc : ℕ) := d+m+i+b+f+pc+16

/-- g is the size of N. The extra bit covers doubling it. -/
def operandBound (g A : ℕ) := g+A+3
def unitBound (g A : ℕ) := 1+3*A+Nat.pow (operandBound g A+1) 2
def timeRate (g A : ℕ) := unitBound g A * 26

def address (a : Source) (c pc : ℕ) :=
  let bits := RouteKeysRAM.Table.bitCount
  addressBound (bits a.d) (bits a.m) (bits a.u) (bits c) (bits a.p) (bits pc)

theorem address_eq (a : Source) (c pc : ℕ) :
    address a c pc = addressBound a.d.size a.m.size a.u.size c.size a.p.size pc.size := by
  simp only [address,RouteKeysRAM.Table.bitCount_eq]

theorem ticks_eq (u : ℕ) : ticks u = 6*u+26 := by unfold ticks; omega

theorem ticks_le (u : ℕ) : ticks u ≤ (u+1)*26 := by rw [ticks_eq]; omega

theorem double_size (n : ℕ) : (2*n).size ≤ n.size+1 := by
  rw [two_mul]
  exact size_add le_rfl le_rfl

theorem dim_size (a : Source) : a.n.size ≤ a.d.size+a.m.size+5 := by
  have h := size_mul (show Nat.size 15 ≤ 4 from Nat.size_le.mpr (by decide)) (le_refl a.d.size)
  apply size_add <;> omega

theorem address_le (a : Source) (c t pc k : ℕ) (lanes : t ≤ 4*a.u) (len : k < 512) :
    addrBits (max (a.stop c t) (pc+k)) ≤ address a c pc := by
  have dim := dim_size a
  have head : (a.p+a.n).size ≤ a.p.size+a.d.size+a.m.size+6 := by
    apply size_add <;> omega
  have rows := size_mul (show Nat.size 8 ≤ 4 from Nat.size_le.mpr (by decide)) (le_refl a.u.size)
  have col : (a.n+4).size ≤ a.d.size+a.m.size+6 := by
    have : Nat.size 4 ≤ 3 := Nat.size_le.mpr (by decide)
    apply size_add <;> omega
  have dest := size_mul (le_refl c.size) col
  have last : a.stop c t ≤ a.p+a.n+8*a.u+c*(a.n+4) := by
    rw [Source.cells,Nat.mul_add c a.n 4,Nat.mul_comm c 4]
    omega
  have inst : (pc+k).size ≤ pc.size+10 := by
    have : k.size ≤ 9 := Nat.size_le.mpr len
    apply size_add <;> omega
  rw [address_eq,addressBound]
  rcases le_total (a.stop c t) (pc+k) with le | le
  · rw [max_eq_right le]
    exact inst.trans (by omega)
  · rw [max_eq_left le]
    refine (Nat.size_le_size last).trans ?_
    apply size_add
    · apply size_add <;> omega
    · omega

variable {a : Source} {c t pc k : ℕ} {P : Image} {s z : CPU}

theorem operands_le (lanes : t ≤ 4*a.u) (len : k < 512) :
    ((narrow a c t).env (pc+k)).width ≤ operandBound a.N.size (address a c pc) := by
  have wd := double_size a.N
  have ptr := address_le a c t pc k lanes len
  simp only [Window.env,narrow,RouteKeysRAM.Table.bitCount_eq,operandBound]
  omega

theorem unit_le (lanes : t ≤ 4*a.u) (len : k < 512) :
    (narrow a c t).unit (pc+k) ≤ unitBound a.N.size (address a c pc) := by
  have ptr := address_le a c t pc k lanes len
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 3 ptr) _)
    (Nat.pow_le_pow_left (Nat.succ_le_succ (operands_le lanes len)) 2)

theorem time_bound (path : Span (narrow a c t) (s.pc+31) P s z (ticks a.u))
    (lanes : t ≤ 4*a.u) :
    z.time ≤ s.time + (a.u+1)*timeRate a.N.size (address a c s.pc) := by
  rw [timeRate,Nat.mul_left_comm (a.u+1)]
  exact path.time.trans (Nat.add_le_add_left
    (Nat.mul_le_mul (unit_le lanes (by decide : 31 < 512)) (ticks_le a.u)) _)

/-- Use the full consumer's envelope for a longer fragment. -/
theorem full_unit_le (lanes : t ≤ 4*a.u) (len : k < 512) :
    (a.window c t).unit (pc+k) ≤ LayerJoin.unitBound a.n a.j a.table.coeffBits
      a.table.pathBits a.u.size (2*a.N).size (address a c pc) := by
  have ptr := address_le a c t pc k lanes len
  have h := LayerJoin.unit_le (a.window c t) a.table a.N (pc+k)
    a.table.fits_coeff a.table.path_bound
  refine h.trans ?_
  unfold LayerJoin.unitBound LayerJoin.operandBound
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 3 ptr) _)
    (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.add_le_add_right (Nat.add_le_add_left ptr _) _)) _)

end CVPRelease.LayerInit
