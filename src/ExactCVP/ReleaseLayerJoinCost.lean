import ExactCVP.ReleaseLayerJoinSizes

/-!
# Instruction and charged time bounds

Here n is the row stride, j the level, x and l the coefficient and path
widths, i and g the bit lengths of u and 2*N, and A the address width.
Only the external factor depends on the row count as a number. At the
root we also charge the output capacity B.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open LinftySVP.Algorithm renaming addressBits → addrBits

namespace CVPRelease.LayerJoin
open RouteKeysRAM (Table)

def stepRate (n j l : ℕ) :=
  RouteKeysRAM.levelBound n j l + 65*((j+2)*n+l) + (100+13*n)

def operandBound (n j x l i g A : ℕ) :=
  RouteKeysRAM.payload n j x l + i + g + A + 2

def unitBound (n j x l i g A : ℕ) :=
  1 + 3*A + Nat.pow (operandBound n j x l i g A + 1) 2

def timeRate (n j x l i g A : ℕ) :=
  unitBound n j x l i g A * stepRate n j l

variable {W : Window} {a : Table} {N B L x l : ℕ}

private theorem producer_bound (a : Table) (r : ℕ) (rows : a.u+1 ≤ r) (hl : a.pathBits ≤ l) :
    a.clock + a.radixBits*(65*a.u+27) ≤
      r*(RouteKeysRAM.levelBound a.n a.j l + 65*((a.j+2)*a.n+l)) := by
  have bits : a.radixBits ≤ (a.j+2)*a.n+l := Nat.add_le_add a.b_le hl
  rw [Nat.mul_add r,← Nat.mul_assoc r 65,Nat.mul_comm (r*65)]
  exact Nat.add_le_add ((a.clock_bound hl).trans (Nat.mul_le_mul_right _ rows))
    (Nat.mul_le_mul bits (by omega))

theorem middle_bound (a : Table) (hl : a.pathBits ≤ l) :
    middleTicks a ≤ (a.u+1)*stepRate a.n a.j l := by
  have first := producer_bound a (a.u+1) le_rfl hl
  rw [middleTicks,(EmitPairs.rate ..).1,stepRate,Nat.mul_add (a.u+1) _ (100+13*a.n)]
  rw [Nat.succ_mul a.u (100+13*a.n),Nat.mul_add a.u 100,Nat.mul_add a.u 27]
  omega

theorem root_bound (a : Table) (B : ℕ) (hl : a.pathBits ≤ l) :
    rootTicks a B ≤ (a.u+B+1)*stepRate a.n a.j l := by
  have first := producer_bound a (a.u+B+1) (by omega) hl
  rw [rootTicks,(EmitPairs.rate ..).1,stepRate,Nat.mul_add (a.u+B+1) _ (100+13*a.n)]
  rw [Nat.succ_mul (a.u+B) (100+13*a.n),Nat.add_mul a.u B (100+13*a.n),
    Nat.mul_add a.u 100,Nat.mul_add B 100,Nat.mul_add B 27]
  omega

theorem width_bound (a : Table) (N : ℕ) (hx : Edge.FitsTable x a.X) (hr : ∀ i, (a.R i).size ≤ l) :
    width a N ≤ RouteKeysRAM.payload a.n a.j x l + a.u.size + (2*N).size := by
  have coeff := a.coeffBits_le hx
  have route := a.pathBits_le hr
  have le := a.payload_le
  rw [width_eq]
  unfold RouteKeysRAM.payload at *
  omega

theorem operand_le (W : Window) (a : Table) (N L : ℕ)
    (hx : Edge.FitsTable x a.X) (hr : ∀ i, (a.R i).size ≤ l) :
    ((tight W a N).env L).width ≤
      operandBound a.n a.j x l a.u.size (2*N).size (addrBits (max W.hi L)) :=
  Nat.add_le_add_right (Nat.add_le_add_right (width_bound a N hx hr) _) _

theorem unit_le (W : Window) (a : Table) (N L : ℕ)
    (hx : Edge.FitsTable x a.X) (hr : ∀ i, (a.R i).size ≤ l) :
    (tight W a N).unit L ≤ unitBound a.n a.j x l a.u.size (2*N).size (addrBits (max W.hi L)) :=
  Nat.add_le_add_left (Nat.pow_le_pow_left (Nat.succ_le_succ (operand_le W a N L hx hr)) 2) _

theorem middle_price (W : Window) (a : Table) (N L : ℕ)
    (hx : Edge.FitsTable x a.X) (hr : ∀ i, (a.R i).size ≤ l) :
    (tight W a N).unit L * middleTicks a ≤
      (a.u+1)*timeRate a.n a.j x l a.u.size (2*N).size (addrBits (max W.hi L)) := by
  rw [timeRate,Nat.mul_left_comm (a.u+1)]
  exact Nat.mul_le_mul (unit_le W a N L hx hr) (middle_bound a (a.pathBits_le hr))

theorem root_price (W : Window) (a : Table) (N L B : ℕ)
    (hx : Edge.FitsTable x a.X) (hr : ∀ i, (a.R i).size ≤ l) :
    (tight W a N).unit L * rootTicks a B ≤
      (a.u+B+1)*timeRate a.n a.j x l a.u.size (2*N).size (addrBits (max W.hi L)) := by
  rw [timeRate,Nat.mul_left_comm (a.u+B+1)]
  exact Nat.mul_le_mul (unit_le W a N L hx hr) (root_bound a B (a.pathBits_le hr))

end CVPRelease.LayerJoin
