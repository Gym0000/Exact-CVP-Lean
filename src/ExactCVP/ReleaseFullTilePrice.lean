import ExactCVP.ReleaseFullTileRun

/-! # Exact fuel and a uniform log-cost bound -/
namespace CVPRelease.FullTile

open CVP.BlockSearch
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun TableAt FitsTable RowAt)
open Split (IntTable)

open Adaptive (Charge)
open WalkFinish (product_size sum_size)

theorem ticks_eq (T d : ℕ) :
    ticks T d = 79 + 24*T*d + 48*T + 36*T^2*d + 57*T^2 := by
  unfold ticks padsTicks tilesTicks triple padTicks rowTicks
  rw [(Edge.tile_rate T d).1]
  ring

theorem ticks_le {T : ℕ} (ht : 0 < T) (d : ℕ) :
    ticks T d ≤ 184*T^2*(d+1) := by
  have sq : T ≤ T^2 := by rw [pow_two]; exact Nat.le_mul_self _
  have aux := Nat.mul_le_mul_right d sq
  rw [ticks_eq,Nat.mul_add,Nat.mul_one,Nat.mul_assoc 184,Nat.mul_assoc 24,Nat.mul_assoc 36]
  omega

/-- The window price at the first instruction after the prologue. -/
def charge (a b c h T d w pc : ℕ) : Charge :=
  let r := VerifyBlock.bitCount (max (window a b c h T d w).hi (pc+232))
  ⟨ticks T d,(1+3*r+Nat.pow (2*w+r+3) 2)*ticks T d⟩

theorem charge_unit (a b c h T d w pc : ℕ) :
    charge a b c h T d w pc =
      ⟨ticks T d,(window a b c h T d w).unit (pc+232)*ticks T d⟩ := by
  simp only [charge, VerifyBlock.bitCount_eq]
  rfl

/-- A common input bit ceiling B can be used across block identifiers and
different scratch locations. It covers the lengths even at stride zero. -/
structure Sizes (a b c h T d B : ℕ) : Prop where
  x : a.size ≤ B
  y : b.size ≤ B
  z : c.size ≤ B
  scratch : h.size ≤ B
  side : T.size ≤ B
  stride : d.size ≤ B

def scale (w B L : ℕ) := 2*w + 2*B + L + 12

def uniform (T d w B L : ℕ) : Charge :=
  ⟨184*Nat.pow T 2*(d+1),920*Nat.pow T 2*(d+1)*Nat.pow (scale w B L) 2⟩

variable {a b c h T d B L pc : ℕ}

theorem Sizes.src_size (s : Sizes a b c h T d B) : (src h T d).size ≤ 2*B+3 := by
  rw [src_eq,Nat.mul_assoc]
  have x := product_size T d
  have y := product_size 3 (T*d)
  rw [show (3:ℕ).size = 2 by decide] at y
  have := s.scratch
  have := s.side
  have := s.stride
  exact (sum_size ..).trans (by omega)

theorem Sizes.base_size (s : Sizes a b c h T d B) : (base h T d).size ≤ 2*B+4 := by
  rw [base_eq,← Dock.dst_eq]
  have := s.src_size
  have := s.side
  exact (Dock.dst_size ..).trans (by omega)

theorem Sizes.address (s : Sizes a b c h T d B) (hl : pc.size ≤ L) (w : ℕ) :
    addressBits (max (window a b c h T d w).hi (pc+232)) ≤ 2*B+L+9 := by
  have z : (pc+232).size ≤ max pc.size 8 + 1 := sum_size pc 232
  have hb : B ≤ 2*B+L+9 := by omega
  exact ShiftBlock.max_size (ShiftBlock.max_size (s.x.trans hb)
    (ShiftBlock.max_size (s.y.trans hb) (ShiftBlock.max_size (s.z.trans hb)
      (s.base_size.trans (by omega))))) (by omega)

theorem unit_le (s : Sizes a b c h T d B) (hl : pc.size ≤ L) (w : ℕ) :
    (window a b c h T d w).unit (pc+232) ≤ 5*(scale w B L)^2 := by
  let r := addressBits (max (window a b c h T d w).hi (pc+232))
  have hr : r ≤ 2*B+L+9 := s.address hl w
  have hw : 2*w+r+3 ≤ scale w B L := by unfold scale; omega
  have sq := Nat.pow_le_pow_left hw 2
  have big : scale w B L ≤ scale w B L ^ 2 := by rw [pow_two]; exact Nat.le_mul_self _
  change 1 + 3*r + (2*w+r+3)^2 ≤ _
  omega

/-- Only the factor T²(d+1) depends on the numerical dimensions
outside the polynomial in bit lengths. -/
theorem polynomial (ht : 0 < T) (s : Sizes a b c h T d B) (hl : pc.size ≤ L) (w : ℕ) :
    (charge a b c h T d w pc).fits (uniform T d w B L) := by
  rw [charge_unit]
  have fuel := ticks_le ht d
  refine ⟨fuel,(Nat.mul_le_mul (unit_le s hl w) fuel).trans_eq ?_⟩
  change _ = 920*T^2*(d+1)*scale w B L^2
  ring

#print axioms charge
#print axioms uniform
#print axioms ticks_eq
#print axioms polynomial

end CVPRelease.FullTile
