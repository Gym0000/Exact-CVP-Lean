import ExactCVP.ReleaseBucketJointPrefix

/-! # The untruncated quota and the two remaining dense checks -/

namespace CVPRelease.BucketJoint

open LinftySVP.Algorithm (Memory State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Coeff)
open BucketDraw (Sample k len ep xp l r h j out)
open FlexBucket (request selected emitted pairedIDs stable overflow)
open Pilot


open CVP.Parameters (Schedule block)
open Spec (Basis)
open Twice (prepare)
open DenseCoeff (Interpreter onDrawWith choose visitWith)
open TileRows (hashPairs tasks hashGate)

variable {n m b p i : ℕ} {xs : List (Coeff n)} {φ : Sample xs.length n}
    {P : Program} {s z : State} {c : Schedule}
    {M : Type → Type} [Monad M]

/-- The next comparison reads the full count in 214, the retained row
count in 100 and the original limit in 102. The caller supplies v. -/
def fitsPairs (mem : Memory) (v : ℕ) : Bool :=
  decide (mem 100 + (v : ℤ) + mem 214 ≤ mem 102)

/-- The caller still has to count the scheduled rectangles. The payload
is decoded only after both cheap checks succeed. -/
def denseTail (c : Schedule) (A : Basis m n) (t t₁ t₂ : Fin m → ℚ)
    (h : Coeff n) (xs ys : List (Coeff n)) (draw : Interpreter n M)
    (mem : Memory) : M (Option (Coeff n)) :=
  if mem 215 = 1 then
    if fitsPairs mem ys.length then
      let raw := R.Check.readPayload xs.get mem
      let bill := Meter.tile c n * tasks (prepare A t t₁ t₂) h ys.length (2^block n) raw
      if xs.length + ys.length + (mem 214).toNat + bill ≤ Meter.limit c n then
        choose A t <$> visitWith A t t₁ t₂ h raw ys draw
      else pure none
    else pure none
  else pure none

namespace Paid
variable (d : Paid P s b p (Meter.limit c n) xs φ z i)
include d

theorem pair_test (v : ℕ) :
    fitsPairs z.mem v = Meter.admitPairs c n xs.length v (hashPairs φ xs).length := by
  rw [fitsPairs, d.frame.inputs.count, d.frame.inputs.quota, d.output.result.count,
    Meter.admitPairs]
  simp only [← Int.natCast_add, Int.ofNat_le]

theorem pair_test_iff (v : ℕ) : fitsPairs z.mem v = true ↔
    xs.length + v + (hashPairs φ xs).length ≤ Meter.limit c n := by
  rw [d.pair_test, Meter.admitPairs, decide_eq_true_eq]

variable (A : Basis m n) (t t₁ t₂ : Fin m → ℚ) (h : Coeff n)
    (ys : List (Coeff n)) (draw : Interpreter n M)

/-- The first cutoff rejects before any interpreter effects. -/
theorem rejected_none (reject : z.mem 215 = 0) :
    onDrawWith c A t t₁ t₂ h xs ys draw φ = pure none := by
  apply DenseCoeff.onDrawWith_timeout
  have := (d.rejection reject).1
  unfold DenseCoeff.charge
  dsimp only
  omega

theorem overflow_none (reject : overflow z.mem = true) :
    onDrawWith c A t t₁ t₂ h xs ys draw φ = pure none :=
  d.rejected_none A t t₁ t₂ h ys draw (of_decide_eq_true reject)

/-- This remains a timeout when the machine has returned a valid stream. -/
theorem pairs_none (excess : fitsPairs z.mem ys.length = false) :
    onDrawWith c A t t₁ t₂ h xs ys draw φ = pure none := by
  have := mt (d.pair_test_iff ys.length).mpr (by simp [excess])
  apply DenseCoeff.onDrawWith_timeout
  unfold DenseCoeff.charge
  dsimp only
  omega

theorem required (ok : hashGate c A t t₁ t₂ h xs ys φ = true) :
    z.mem 215 = 1 ∧ fitsPairs z.mem ys.length = true := by
  have le := (DenseCoeff.gate_charge ..).mp ok
  unfold DenseCoeff.charge at le
  dsimp only at le
  rw [d.output.result.flag, d.pair_test_iff]
  exact ⟨ite_eq_left (by omega), by omega⟩

/-- With a positive row count, equality at the first cutoff necessarily
fails the second one. No assumption on the other side is needed. -/
theorem equality_none (pos : 0 < xs.length)
    (eq : (hashPairs φ xs).length = Meter.limit c n) :
    z.mem 215 = 1 ∧ fitsPairs z.mem ys.length = false ∧
    onDrawWith c A t t₁ t₂ h xs ys draw φ = pure none := by
  have excess : fitsPairs z.mem ys.length = false := by
    rw [d.pair_test, Meter.admitPairs, decide_eq_false_iff_not]
    omega
  exact ⟨(d.output.result.equality eq).2.1,excess,d.pairs_none A t t₁ t₂ h ys draw excess⟩

/-- The complete guarded computation can continue from the machine
words, without resampling and without any lawfulness property of M. -/
theorem continue_dense :
    onDrawWith c A t t₁ t₂ h xs ys draw φ = denseTail c A t t₁ t₂ h xs ys draw z.mem := by
  unfold denseTail
  by_cases ok : (hashPairs φ xs).length ≤ Meter.limit c n
  · have acc := d.output.result.accept ok
    rw [ite_eq_left acc.1]
    by_cases small : fitsPairs z.mem ys.length = true
    · rw [ite_eq_left small, acc.2.2.2.2, d.output.result.count, Int.toNat_natCast]
      by_cases pay : DenseCoeff.charge c A t t₁ t₂ h xs ys φ ≤ Meter.limit c n
      · rw [DenseCoeff.onDrawWith_keep c A t t₁ t₂ h xs ys draw φ pay]
        exact (ite_eq_left pay).symm
      · rw [DenseCoeff.onDrawWith_timeout c A t t₁ t₂ h xs ys draw φ (Nat.lt_of_not_ge pay)]
        exact (ite_eq_right pay).symm
    · rw [ite_eq_right small]
      exact d.pairs_none A t t₁ t₂ h ys draw (Bool.eq_false_iff.mpr small)
  · have rej := (d.output.result.reject (Nat.lt_of_not_ge ok)).1
    rw [ite_eq_right (by omega : ¬ z.mem 215 = 1)]
    exact d.rejected_none A t t₁ t₂ h ys draw rej

end Paid

/-- Every exit admits the same continuation law, with a single numeric
quota independent of the two input lengths. -/
theorem metered (h : Input b p (Meter.limit c n) xs s.mem)
    (live : s.halted = false) (place : At P s.pc (program s.pc)) :
    ∃ μ, Joint P s b p (Meter.limit c n) xs μ ∧
      ∀ x ∈ μ.support, ∀ (A : Basis m n) (t t₁ t₂ : Fin m → ℚ) (shift : Coeff n)
        (ys : List (Coeff n)) (draw : Interpreter n M),
        (x.state.mem 215 = 0 → onDrawWith c A t t₁ t₂ shift xs ys draw x.value = pure none) ∧
        (fitsPairs x.state.mem ys.length = false →
          onDrawWith c A t t₁ t₂ shift xs ys draw x.value = pure none) ∧
        onDrawWith c A t t₁ t₂ shift xs ys draw x.value =
          denseTail c A t t₁ t₂ shift xs ys draw x.state.mem := by
  obtain ⟨μ,cert⟩ := joint h live place
  refine ⟨μ,cert,?_⟩
  intro x hx A t t₁ t₂ shift ys draw
  have result := cert.supported x hx
  exact ⟨result.rejected_none A t t₁ t₂ shift ys draw,
    result.pairs_none A t t₁ t₂ shift ys draw, result.continue_dense A t t₁ t₂ shift ys draw⟩

#print axioms fitsPairs
#print axioms denseTail
#print axioms Paid.rejected_none
#print axioms Paid.overflow_none
#print axioms Paid.required
#print axioms Paid.continue_dense
#print axioms metered

end CVPRelease.BucketJoint
