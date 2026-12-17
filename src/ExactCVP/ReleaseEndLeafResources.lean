import ExactCVP.ReleaseEndLeafPolynomial
import ExactCVP.ReleaseEndLeafDispatch

/-! # Applying the fixed-degree bounds to the actual caller's execution -/

namespace CVPRelease.EndLeaf

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber CVPBase RationalChart
open PickRow (Prepared Bases)

open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open TapeRAM (tapeTicks tapeOut baseline)
variable {d r D k H Y p dst : ℕ} {c : Prepared d r D k} {a : Bases}
    {m u : Memory} {W : Window}
variable {P : Program} {s y z v u' : State} {rev : ℕ}

theorem Sizes.width {R A n s L H Y S : ℕ} (b : Sizes R A n s L H Y S) :
    tapeLimit n s L H + dataWidth n s L H Y S + addressWidth A n s L H + 2 ≤
      wordFactor * R^8 := by
  have t := b.tape_le.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right b.pos (by decide : 4 ≤ 8)))
  have w := b.width_le
  have a := b.address_le
  have r8 : R ≤ R^8 := by simpa using Nat.pow_le_pow_right b.pos (by decide : 1 ≤ 8)
  have pos := b.pos
  unfold wordFactor
  rw [Nat.add_mul,Nat.add_mul]
  omega

/-- In particular the child count contributes only its binary length.
The position of the return PC is paid through the bit sizes of the bases. -/
def size (c : Prepared d r D k) (a : Bases) (p dst pc H Y : ℕ) :=
  radius (baseBits a p dst pc) (15*d+r) c.leaf.p (ScalarBounds.bits c.xs.length) H Y
    (ShearRAM.shearBits c.J)

theorem size_eq (c : Prepared d r D k) (a : Bases) (p dst pc H Y : ℕ) :
    size c a p dst pc H Y = baseBits a p dst pc + (15*d+r) + c.nOrig^3 +
      (Nat.log 2 c.xs.length + 1) + H + Y + ((c.J+2)/3 + 1) + 1 := by
  have len : c.xs.length.size = Nat.log 2 c.xs.length + 1 := c.leaf.log_size
  rw [size,ScalarBounds.bits_eq_size,len]
  rfl

theorem cap_le (c : Prepared d r D k) (a : Bases) (p dst pc H Y : ℕ) :
    let R := size c a p dst pc H Y
    let bound := cap c a p dst pc H Y
    bound.ticks ≤ tickFactor * R^5 ∧ bound.time ≤ timeFactor * R^21 := by
  intro R bound
  have b := sizes (baseBits a p dst pc) (15*d+r) c.leaf.p (ScalarBounds.bits c.xs.length)
    H Y (ShearRAM.shearBits c.J)
  exact ⟨(Nat.le_add_left ..).trans ((Nat.le_add_left ..).trans b.total_steps),
    (Nat.mul_le_mul_left _ (Nat.le_add_left _ 1)).trans
      ((Nat.le_add_left ..).trans b.time_le)⟩

theorem env_le (hq : 0 < c.Q) (fields : PickRow.Chart c.leaf H)
    (a : Bases) (p dst pc Y : ℕ) {len : ℕ} (hl : len ≤ 565) :
    ((window c a p dst H Y).env (pc+len)).width ≤ wordFactor * (size c a p dst pc H Y)^8 := by
  have b := sizes (baseBits a p dst pc) (15*d+r) c.leaf.p (ScalarBounds.bits c.xs.length)
    H Y (ShearRAM.shearBits c.J)
  exact (Nat.add_le_add_right (Nat.add_le_add (Nat.le_add_left ..)
    (address_le hq fields a p dst pc Y hl)) 2).trans b.width

/-- The prefix bound quantifies over every actually fetched instruction.
The returned peak accounts for arbitrary dirty entry contents. -/
theorem Execution.polynomial (e : Execution P s y z u' v c a p dst H Y rev)
    (hq : 0 < c.Q) (fields : PickRow.Chart c.leaf H) :
    let R := size c a p dst s.pc H Y
    fuel c rev ≤ tickFactor * R^5 ∧
    PrefixBounds P s (fuel c rev) (window c a p dst H Y).hi (wordFactor * R^8) ∧
    v.time ≤ s.time + timeFactor * R^21 ∧
    v.peak ≤ max s.peak (space s.mem + 2*(timeFactor * R^21)) := by
  intro R
  obtain ⟨count,time⟩ := cap_le c a p dst s.pc H Y
  have width := env_le hq fields a p dst s.pc Y (len := (lowered text).size)
    (by rw [text_size]; decide)
  exact ⟨e.paid.count.trans count,e.paid.bounds.mono le_rfl width,
    e.paid.cost.trans (Nat.add_le_add_left time _), e.paid.peak.trans
      (max_le_max_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ time) _))⟩

variable {q : Request d r D k} {ret : Sample q → State} {rv : Sample q → ℕ}

theorem freshCap_le (q : Request d r D k) (a : Bases) (p dst pc H Y : ℕ) :
    let R := size q.base a p dst (pc+15) H Y
    let bound := freshCap q a p dst pc H Y
    bound.ticks ≤ tickFactor * R^5 ∧ bound.time ≤ timeFactor * R^21 := by
  intro R bound
  have b := sizes (baseBits a p dst (pc+15)) (15*d+r) q.base.leaf.p (ScalarBounds.bits q.xs.length)
    H Y (ShearRAM.shearBits q.J)
  exact ⟨(Nat.add_le_add_left (Nat.le_add_left _ 1) _).trans b.total_steps,
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_left _ 1)) _).trans b.time_le⟩

theorem FreshExecution.polynomial (e : FreshExecution P s q a p dst H Y ret rv)
    (hq : 0 < q.Q) (fields : PickRow.Chart q.base.leaf H) (t : Sample q) :
    let R := size q.base a p dst (s.pc+15) H Y
    let first := tapeTicks q.reader.count
    let last := (bill q s ret rv t).ticks
    let hi := (window q.base a p dst H Y).hi
    first + last ≤ tickFactor * R^5 ∧
    PrefixBounds P s first hi (wordFactor * R^8) ∧
    PrefixBounds P (tapeOut s t) last hi (wordFactor * R^8) ∧
    (ret t).time ≤ s.time + timeFactor * R^21 ∧
    (ret t).peak ≤ baseline s + 2*(timeFactor * R^21) := by
  intro R first last hi
  obtain ⟨count,time⟩ := freshCap_le q a p dst s.pc H Y
  obtain ⟨fuel,_,_,_,_,_,clock,peak,_⟩ := e.returned t
  have b := sizes (baseBits a p dst (s.pc+15)) (15*d+r) q.base.leaf.p (ScalarBounds.bits q.xs.length)
    H Y (ShearRAM.shearBits q.J)
  have src := src_le q a p dst H Y
  have addr := (Nat.size_le_size (max_le_max_right (s.pc+15) src)).trans
    (address_le hq fields a p dst (s.pc+15) Y (len := 0) (by decide))
  have wid := (Nat.add_le_add_right (Nat.add_le_add
    ((tape_le hq fields).trans (Nat.le_add_right ..)) addr) 2).trans b.width
  obtain ⟨_,_,_,leaf⟩ := e.leaf t
  have data := leaf.paid.bounds
  rw [e.draw.call.pc t] at data
  exact ⟨fuel.trans count,e.bounds.mono src wid,
    data.mono le_rfl (env_le hq fields a p dst (s.pc+15) Y (by rw [text_size]; decide)),
    clock.trans (Nat.add_le_add_left time _),
    peak.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ time) _)⟩

#print axioms size
#print axioms size_eq
#print axioms cap_le
#print axioms env_le
#print axioms Execution.polynomial
#print axioms freshCap_le
#print axioms FreshExecution.polynomial

end CVPRelease.EndLeaf
