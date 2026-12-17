import ExactCVP.ReleaseEndLeafFresh

/-! # Fixed degrees in supplied widths and the binary size of the list -/

namespace CVPRelease.EndLeaf

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber CVPBase RationalChart
open PickRow (Prepared Bases)

variable {R A n s L H Y S : ℕ}

/-- Simultaneous domination by a common positive parameter. This also
works with upper bounds supplied uniformly for several different leaves. -/
structure Sizes (R A n s L H Y S : ℕ) : Prop where
  pos : 1 ≤ R
  addr : A ≤ R
  dim : n ≤ R
  precision : s ≤ R
  length : L ≤ R
  chart : H ≤ R
  child : Y ≤ R
  shear : S ≤ R

def radius (A n s L H Y S : ℕ) := A+n+s+L+H+Y+S+1

theorem sizes (A n s L H Y S : ℕ) : Sizes (radius A n s L H Y S) A n s L H Y S := by
  unfold radius
  constructor <;> omega

private theorem prev (hr : 1 ≤ R) (d : ℕ) : R^d ≤ R^(d+1) :=
  Nat.pow_le_pow_right hr (Nat.le_succ d)

theorem Sizes.steps_le (b : Sizes R A n s L H Y S) :
    steps n s L H Y ≤ steps 1 1 1 1 1 * R^5 := by
  calc
    _ ≤ steps R R R R R := by
      rw [steps_eq,steps_eq]
      obtain ⟨_,_,hn,hs,hl,hh,hy,_⟩ := b
      gcongr
    _ ≤ _ := by
      have a := prev b.pos 1
      have c := prev b.pos 2
      have d := prev b.pos 3
      have e := prev b.pos 4
      have := b.pos
      rw [steps_eq,steps_eq]
      ring_nf at a c d e ⊢
      omega

theorem Sizes.tape_le (b : Sizes R A n s L H Y S) :
    tapeLimit n s L H ≤ tapeLimit 1 1 1 1 * R^4 := by
  calc
    _ ≤ tapeLimit R R R R := by
      obtain ⟨_,_,hn,hs,hl,hh,_,_⟩ := b
      unfold tapeLimit
      change _ + n * (774840978 * (s+3)^2 * _) ≤ _ + R * (774840978 * (R+3)^2 * _)
      gcongr
    _ ≤ _ := by
      have a := prev b.pos 1
      have c := prev b.pos 2
      have d := prev b.pos 3
      have := b.pos
      unfold tapeLimit
      simp only [show ∀ x : ℕ, Nat.pow x 2 = x^2 from fun _ => rfl]
      ring_nf at a c d ⊢
      omega

theorem Sizes.width_le (b : Sizes R A n s L H Y S) :
    dataWidth n s L H Y S ≤ dataWidth 1 1 1 1 1 1 * R^8 := by
  calc
    _ ≤ dataWidth R R R R R R := by
      rw [data_eq,data_eq]
      obtain ⟨_,_,hn,hs,hl,hh,hy,hS⟩ := b
      gcongr
    _ ≤ _ := by
      have a := prev b.pos 1
      have c := prev b.pos 2
      have d := prev b.pos 3
      have e := prev b.pos 4
      have f := prev b.pos 5
      have g := prev b.pos 6
      have h := prev b.pos 7
      have := b.pos
      rw [data_eq,data_eq]
      ring_nf at a c d e f g h ⊢
      omega

theorem Sizes.address_le (b : Sizes R A n s L H Y S) :
    addressWidth A n s L H ≤ 96 * R := by
  obtain ⟨hr,ha,hn,hs,hl,hh,_,_⟩ := b
  unfold addressWidth
  omega

/-- Global constants. Both the deterministic and fresh entries fit the
same bounds. The extra one covers a positive dispatch test. -/
def tickFactor := 8*tapeLimit 1 1 1 1 + 8 + (1 + steps 1 1 1 1 1)
def wordFactor := tapeLimit 1 1 1 1 + dataWidth 1 1 1 1 1 1 + 99
def timeFactor := (289 + wordFactor*wordFactor) * tickFactor

theorem Sizes.total_steps (b : Sizes R A n s L H Y S) :
    8*tapeLimit n s L H + 8 + (1+steps n s L H Y) ≤ tickFactor * R^5 := by
  have t : tapeLimit n s L H ≤ tapeLimit 1 1 1 1 * R^5 :=
    b.tape_le.trans (Nat.mul_le_mul_left _ (prev b.pos 4))
  have j := b.steps_le
  have one : 1 ≤ R^5 := Nat.one_le_pow _ _ b.pos
  unfold tickFactor
  simp only [Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
  omega

theorem Sizes.unit_le (b : Sizes R A n s L H Y S) {B : ℕ}
    (hB : B ≤ tapeLimit n s L H + dataWidth n s L H Y S) :
    1 + 3*addressWidth A n s L H + (B+addressWidth A n s L H+3)^2 ≤
      (289 + wordFactor*wordFactor) * R^16 := by
  have t := b.tape_le.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right b.pos (by decide : 4 ≤ 8)))
  have w := b.width_le
  have a := b.address_le
  have r8 : R ≤ R^8 := by simpa using Nat.pow_le_pow_right b.pos (by decide : 1 ≤ 8)
  have r16 : R ≤ R^16 := by simpa using Nat.pow_le_pow_right b.pos (by decide : 1 ≤ 16)
  have pos := b.pos
  have width : B + addressWidth A n s L H + 3 ≤ wordFactor * R^8 := by
    unfold wordFactor
    rw [Nat.add_mul,Nat.add_mul]
    omega
  rw [Nat.add_mul]
  refine Nat.add_le_add (by omega) ?_
  calc
    _ ≤ (wordFactor * R^8)^2 := Nat.pow_le_pow_left width _
    _ = _ := by ring

/-- Time degree 21 comprises two magnitude factors of degree eight and
an instruction count of degree five. No numeric list length occurs. -/
theorem Sizes.time_le (b : Sizes R A n s L H Y S) :
    let T := tapeLimit n s L H
    let B := addressWidth A n s L H
    ReverseRAM.charge B T (8*T+8) +
        ReverseRAM.charge B (dataWidth n s L H Y S) (1+steps n s L H Y) ≤
      timeFactor * R^21 := by
  intro T B
  have draw := b.unit_le (Nat.le_add_right (tapeLimit n s L H) (dataWidth n s L H Y S))
  have read := b.unit_le (Nat.le_add_left (dataWidth n s L H Y S) (tapeLimit n s L H))
  refine (Nat.add_le_add (Nat.mul_le_mul_right _ draw) (Nat.mul_le_mul_right _ read)).trans ?_
  rw [← Nat.mul_add]
  refine (Nat.mul_le_mul_left _ b.total_steps).trans ?_
  unfold timeFactor
  exact le_of_eq (by ring)

#print axioms radius
#print axioms tickFactor
#print axioms wordFactor
#print axioms timeFactor
#print axioms Sizes.steps_le
#print axioms Sizes.tape_le
#print axioms Sizes.width_le
#print axioms Sizes.time_le

end CVPRelease.EndLeaf
