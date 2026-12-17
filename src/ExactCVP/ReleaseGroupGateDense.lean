import ExactCVP.ReleaseGroupGateHandoff

/-! # Interpretation of a first-gate return

This file specifies the remaining comparison. The machine fragment stops
before counting tiles or running any experiment. Its saved balance is
signed on both exits, including the boundary where it is zero.
-/

namespace CVPRelease.GroupGate

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Coeff)
open Edge (TableAt RowAt ExactRun)
open GroupBuild (Below)
open TileRows (hashPairs chosen)
open FlexBucket (emitted pairedIDs)

open Spec (Basis)
open CVP.Parameters (block)
open DenseCoeff (Interpreter onDrawWith choose visitWith)

variable {m n : ℕ} {D : Data m n} {a : D.Draw} {s z : Memory}

variable {M : Type → Type} [Monad M]

/-- The as-yet unmeasured work of the grouped search. -/
def Data.tasks (D : Data m n) (a : D.Draw) :=
  TileRows.tasks D.C D.shift D.v (2^block n) (hashPairs a D.xs)

/-- The second test is pending even with a full raw stream. -/
def remaining (D : Data m n) (z : Memory) (tasks : ℕ) : Bool :=
  if z 255 = 0 then decide (((Meter.tile D.c n * tasks : ℕ) : ℤ) ≤ z 251) else false

/-- Semantic continuation for a given interpreter. The failure branch
uses no raw list. The accepted branch reads the original signed payloads. -/
def continueWith (D : Data m n) (B : Basis m n) (t t₁ t₂ : Fin m → ℚ)
    (draw : Interpreter n M) (z : Memory) : M (Option (Coeff n)) :=
  if z 255 = 0 then
    let raw := readRaw n z
    let bill := Meter.tile D.c n * TileRows.tasks (Twice.prepare B t t₁ t₂) D.shift
      D.v (2^block n) raw
    if (bill : ℤ) ≤ z 251 then choose B t <$> visitWith B t t₁ t₂ D.shift raw D.ys draw
    else pure none
  else pure none

namespace Output

variable (o : Output D a z)
include o

theorem remaining_iff (tasks : ℕ) :
    remaining D z tasks = true ↔ D.total a + Meter.tile D.c n * tasks ≤ D.Q := by
  rw [remaining,o.balance]
  split
  · rw [decide_eq_true_eq]
    omega
  · next no =>
    have bad := mt o.decision.1.mpr no
    unfold Data.Pass at bad
    simp only [Bool.false_eq_true,false_iff]
    omega

theorem meter (tasks : ℕ) :
    remaining D z tasks = Meter.accept D.c n D.u D.v (D.K a) tasks := by
  apply Bool.eq_iff_iff.mpr
  rw [o.remaining_iff,Meter.accept_iff]

theorem at_limit (eq : D.total a = D.Q) :
    z 255 = 0 ∧ z 251 = 0 ∧ ∀ tasks, remaining D z tasks = true ↔ tasks = 0 := by
  refine ⟨o.decision.1.mpr eq.le,by rw [o.balance,eq,sub_self],fun tasks => ?_⟩
  have pos : 0 < Meter.tile D.c n := Nat.two_pow_pos _
  rw [o.remaining_iff,eq]
  simp [pos.ne']

theorem hash_gate (B : Basis m n) (t t₁ t₂ : Fin m → ℚ)
    (original : D.C = Twice.prepare B t t₁ t₂) :
    remaining D z (D.tasks a) = TileRows.hashGate D.c B t t₁ t₂ D.shift D.xs D.ys a := by
  apply Bool.eq_iff_iff.mpr
  rw [o.remaining_iff,DenseCoeff.gate_charge,Data.tasks,original]
  rfl

variable (B : Basis m n) (t t₁ t₂ : Fin m → ℚ) (draw : Interpreter n M)

/-- Failure is a timeout for every interpretation, without a lawfulness
assumption and independently of the matrix or target. -/
theorem rejected_none (bad : z 255 = 1) :
    onDrawWith D.c B t t₁ t₂ D.shift D.xs D.ys draw a = pure none := by
  have gt := o.decision.2.1.mp bad
  apply DenseCoeff.onDrawWith_timeout
  exact gt.trans_le (Nat.le_add_right ..)

theorem continue_dense :
    onDrawWith D.c B t t₁ t₂ D.shift D.xs D.ys draw a = continueWith D B t t₁ t₂ draw z := by
  unfold continueWith
  by_cases ok : D.Pass a
  · rw [ite_eq_left (o.decision.1.mpr ok),o.raw ok]
    let work := TileRows.tasks (Twice.prepare B t t₁ t₂) D.shift D.v (2^block n)
      (hashPairs a D.xs)
    have cmp : ((Meter.tile D.c n * work : ℕ) : ℤ) ≤ z 251 ↔
        DenseCoeff.charge D.c B t t₁ t₂ D.shift D.xs D.ys a ≤ D.Q := by
      rw [o.balance]
      change _ ↔ D.total a + Meter.tile D.c n * work ≤ D.Q
      omega
    by_cases pay : ((Meter.tile D.c n * work : ℕ) : ℤ) ≤ z 251
    · rw [DenseCoeff.onDrawWith_keep _ _ _ _ _ _ _ _ _ _ (cmp.mp pay)]
      exact (ite_eq_left pay).symm
    · rw [DenseCoeff.onDrawWith_timeout _ _ _ _ _ _ _ _ _ _ (lt_of_not_ge (mt cmp.mpr pay))]
      exact (ite_eq_right pay).symm
  · rw [ite_eq_right (mt o.decision.1.mp ok)]
    exact o.rejected_none B t t₁ t₂ draw (o.decision.2.1.mpr (lt_of_not_ge ok))

end Output

#print axioms Output.remaining_iff
#print axioms Output.meter
#print axioms Output.at_limit
#print axioms Output.hash_gate
#print axioms Output.rejected_none
#print axioms Output.continue_dense

end CVPRelease.GroupGate
