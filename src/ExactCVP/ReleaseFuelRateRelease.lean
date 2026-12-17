import ExactCVP.ReleaseFuelRateUniform

/-! # An executable bound for arbitrary calls, before grid specialization -/
namespace CVPRelease.FuelRate

open Spec (Basis Coeff cvpBits)
open FinishRate (rowWidth)
open LinftySVP.Algorithm (Program State)
open CVP.Parameters (HasRate Cost)

/-- Integer decoding for the standalone cost calculator. It need not
receive the normalized numerator or the measured cap. -/
def correctionCap (c : Call) :=
  CleanList.cap c.A c.d (GridSolve.decode (c.x,c.y))

def inputBits (c : Call) :=
  c.m+c.n+InputBounds.publicLength c.A c.t + rowWidth c.raw + rowWidth c.us +
  Moves.bits c.R + Moves.bits c.K + Moves.bits c.plan.free + Moves.bits c.p +
  Moves.bits (c.pc+107) + Moves.bits c.a + Moves.bits c.d + Moves.bits c.x + Moves.bits c.y +
  Moves.bits c.b.natAbs + Moves.bits c.q.natAbs + Moves.bits (correctionCap c)

def cost (c : Call) := FinishRate.count c.R c.K (correctionCap c) * unit (inputBits c)

/-- For general calls the operand bound additionally uses the computed
cap as a number. The price polynomial uses its binary length only. -/
def workspaceBits (c : Call) := inputBits c + correctionCap c

def capacity (c : Call) := c.plan.free + FinishRate.cells c.m c.n c.R c.K c.R

variable {c : Call} {s z : State} {H : Program}

theorem correctionCap_eq (c : Call) : correctionCap c = c.cap := by
  rw [correctionCap,GridSolve.decode_eq]
  rfl

theorem small (c : Call) : Small c (inputBits c) := by
  have h : c.tail.p.cap = correctionCap c := (correctionCap_eq c).symm
  constructor
  · constructor
    all_goals simp only [inputBits,Moves.bits_eq,InputBounds.publicLength_eq,
      FinishRate.inputWidth_eq,h,Call.R,Call.K]
    all_goals first | omega | (change c.plan.free.size ≤ _; omega)
  all_goals simp only [inputBits,Moves.bits_eq]; omega

theorem Small.mono {x y : ℕ} (h : Small c x) (le : x ≤ y) : Small c y :=
  ⟨⟨h.suffix.rows.trans le,h.suffix.cols.trans le,h.suffix.wire.trans le,
    h.suffix.coords.trans le,h.suffix.roots.trans le,h.suffix.moves.trans le,
    h.suffix.cursor.trans le,h.suffix.cap.trans le,h.suffix.allowance.trans le,
    h.suffix.depth.trans le,h.suffix.num.trans le,h.suffix.den.trans le,h.suffix.site.trans le⟩,
    h.source.trans le,h.x.trans le,h.y.trans le⟩

theorem price_le (c : Call) : c.price ≤ cost c := by
  rw [cost,correctionCap_eq]
  exact (small c).price

theorem capacity_le (c : Call) :
    c.endAt ≤ capacity c ∧ (capacity c).size ≤
      max c.plan.free.size (FinishRate.cellBits c.m c.n c.R.size c.K.size) + 1 := by
  refine ⟨c.cursor.2.1,(FinishRate.size_add ..).trans ?_⟩
  exact Nat.add_le_add_right (max_le_max le_rfl (FinishRate.cells_size _ _ _ _ le_rfl)) _

/-- The exact path, including dirty scratch, with no external size
assumptions. Both charges and the storage limit precede execution. -/
theorem release (load : Ready c s) (here : Guest.Placed H s.pc (ListFuel.program s.pc)) :
    ∃ z k, Return c H s z k (workspaceBits c) (cost c) ∧
      (z.mem 248).toNat ≤ capacity c ∧
      (Guest.Clean c.plan.free s.mem → Guest.Clean (z.mem 248).toNat z.mem) := by
  obtain ⟨z,k,h⟩ := placed load here
  refine ⟨z,k,h.returned ((small c).mono (Nat.le_add_right ..))
    ((correctionCap_eq c).ge.trans (Nat.le_add_left ..)) (price_le c),?_,?_⟩
  · rw [h.readback.2.2.1,Int.toNat_natCast]
    exact (capacity_le c).1
  · exact h.clean (c.capacity.1.trans ((Nat.le_add_right ..).trans c.capacity.2.1))

#print axioms correctionCap
#print axioms inputBits
#print axioms cost
#print axioms capacity
#print axioms workspaceBits
#print axioms price_le
#print axioms capacity_le
#print axioms release

end CVPRelease.FuelRate
