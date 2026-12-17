import ExactCVP.ReleaseListRise
import ExactCVP.ReleaseSpineBudget
import ExactCVP.ReleaseLayerPrice
import ExactCVP.ReleaseTreeTailRate
import ExactCVP.ReleaseVacantRate
import ExactCVP.ReleaseHeadRate
import ExactCVP.ReleaseLinkRate
import ExactCVP.ReleaseJoinEnvelope

/-!
# One auxiliary emission, charged at the original split

There are three single charges in units of U. Together with at most
3R forest items and R+1 completion items they cost at most 4(R+1) units.
The table has its own per-child price. Neither the number of records
nor the numerical allocation increment enters the scalar.
-/
namespace CVPRelease.AuxLedger

open CVP.Parameters (Cost HasRate)
open LinkRate (const_rate scale_rate mul_zero_rate)
open SpineBudget (rowLimit residual volume)
open AuxEntry (Job Valid)

variable {m n d b U V F grow : ℕ} {j : Job m n}

/-- Eight instructions of header installation, including the relocated PC. -/
def header (b : ℕ) := LayerPrice.unitCost b (4*b) * 8

/-- Save and restore, including the possible carry at the new frontier. -/
def frame (b : ℕ) := 1144 + 59*b

/-- A rate-zero price per item, with the four worker units explicit. -/
def scalar (b U : ℕ) := header b + frame b + LayerPrice.R b + 4*U

/-- The unit passed to the rise loop for a single invocation. -/
def fee (n d b U : ℕ) := (rowLimit n d + 1) * scalar b U

/-- The emitted arguments have split zero. The original split d caps
their multiplicities via the residual rank. -/
theorem multiplicities (ok : Valid j) (rank : j.cur.cols ≤ residual n d) :
    (AuxSeal.args ok).slots ≤ rowLimit n d ∧
      volume (AuxSeal.args ok) ≤ rowLimit n d * 3 := by
  have h := ForestCost.rows_mono n (SpineLaw.confidence n) rank
  exact ⟨(SpineBudget.emit_eq n j.cur.cols j.cur.result.index
    (AuxSeal.next ok + 8)).2.2.2.1.trans_le h,
    (SpineBudget.emit_le ..).trans (Nat.mul_le_mul_right 3 h)⟩

/-- Width of the last address, even when the allocation crosses a power of two. -/
theorem last_bits {last : ℕ} (start : F.size ≤ b) (inc : grow.size ≤ b)
    (space : last ≤ F + grow) : last.size ≤ b+1 :=
  (Nat.size_le_size space).trans (ScalarBounds.size_add start inc)

/-- The full frame cost, with no factor on the inner price. -/
theorem timeBound_le {w last : ℕ} (price : ℕ) (start : F.size ≤ b)
    (save : w ≤ b) (inc : grow.size ≤ b) (space : last ≤ F + grow) :
    RiseFrame.timeBound F w last.size price ≤ price + frame b := by
  rw [RiseFrame.time_formula, frame]
  have h := last_bits start inc space
  change price + 1141 + 38 * F.size + 18 * w + 3 * last.size ≤ _
  omega

/-- Counts before rounding the fixed charges up to a common per-row price.
The three one-time units pay cache reconstruction, chart and publication. -/
theorem workers_le {R v k : ℕ} (forest : v ≤ R*3) (finish : k ≤ R) (U : ℕ) :
    U + U + U + (v*U + (k+1)*U) ≤ (R+1)*(4*U) := by
  calc
    _ = (3 + (v + (k+1))) * U := by ring
    _ ≤ ((R+1)*4) * U := Nat.mul_le_mul_right _ (by omega)
    _ = _ := Nat.mul_assoc ..

/-- Keep the header and wrapper one-time charges and use the actual
number of children in the table allowance. -/
theorem combine {R N v k : ℕ} (fv : v ≤ R*3) (fk : k ≤ R) (b U : ℕ) :
    U + (header b + (N+1)*LayerPrice.R b) + U + U + (v*U + (k+1)*U) + frame b ≤
      header b + frame b + (N+1)*LayerPrice.R b + (R+1)*(4*U) := by
  have h := workers_le fv fk U
  omega

theorem round_up {R N : ℕ} (rows : N ≤ R) (b U : ℕ) :
    header b + frame b + (N+1)*LayerPrice.R b + (R+1)*(4*U) ≤ (R+1)*scalar b U := by
  rw [scalar, Nat.mul_add, Nat.mul_add]
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos R))
    (Nat.mul_le_mul_right _ (Nat.succ_le_succ rows))) _

/-- Any single larger per-item envelope can be used directly. -/
theorem fee_le (n d : ℕ) (h : scalar b U ≤ V) :
    fee n d b U ≤ (rowLimit n d + 1)*V := Nat.mul_le_mul_left _ h

/-- If all three estimates and the worker prices are already in the same
units, seven copies suffice. This does not require a positive unit. -/
theorem common_le (h : header b ≤ V) (f : frame b ≤ V) (t : LayerPrice.R b ≤ V)
    (u : U ≤ V) : scalar b U ≤ 7*V := by
  unfold scalar
  omega

section Rates
variable {B W : Cost} {D E : ℕ → ℕ} {r : ℝ}

theorem header_rate (hb : HasRate B 0) : HasRate (fun n L => header (B n L)) 0 :=
  mul_zero_rate (LayerPrice.unit_rate hb (scale_rate 4 hb)) (const_rate 8)

theorem frame_rate (hb : HasRate B 0) : HasRate (fun n L => frame (B n L)) 0 :=
  (const_rate 1144).add (scale_rate 59 hb)

theorem scalar_rate (hb : HasRate B 0) (hw : HasRate W 0) :
    HasRate (fun n L => scalar (B n L) (W n L)) 0 :=
  (((header_rate hb).add (frame_rate hb)).add (LayerPrice.R_rate hb)).add (scale_rate 4 hw)

/-- The extra row for the empty case costs at most one more copy of the
positive row cap. This works with any common envelope of rate zero. -/
theorem envelope_rate (red : SpineBudget.Reduction D E r) (hw : HasRate W 0) :
    HasRate (fun n L => (rowLimit n (D n) + 1) * W n L) (1-16*r) := by
  have h : HasRate (fun n _ => rowLimit n (D n) + 1) (1-16*r) := by
    refine (scale_rate 2 red.rowLimit_rate).mono fun n _ => ?_
    have pos : 0 < rowLimit n (D n) := ForestCost.rows_pos ..
    omega
  exact mul_zero_rate h hw

theorem fee_rate (red : SpineBudget.Reduction D E r) (hb : HasRate B 0) (hw : HasRate W 0) :
    HasRate (fun n L => fee n (D n) (B n L) (W n L)) (1-16*r) :=
  envelope_rate red (scalar_rate hb hw)

end Rates

#print axioms header
#print axioms frame
#print axioms scalar
#print axioms fee
#print axioms multiplicities
#print axioms timeBound_le
#print axioms combine
#print axioms round_up
#print axioms fee_le
#print axioms common_le
#print axioms scalar_rate
#print axioms fee_rate

end CVPRelease.AuxLedger
