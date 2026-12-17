module

public import GDD.Coins.Row
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! The finite seed and its uniform single-key and two-key integer outputs. -/

open MeasureTheory ProbabilityTheory Function
open scoped ENNReal BigOperators

public section

namespace GDD.Coins

/-- A `p`-bit word ordered from the most significant bit to the least significant bit. -/
@[expose] def binaryEquiv : (p : ℕ) → (Fin p → Fin 2) ≃ Fin (2 ^ p)
  | 0 => (Equiv.ofUnique _ _ : (Fin 0 → Fin 2) ≃ Fin 1)
  | p + 1 =>
    (Fin.consEquiv (fun _ => Fin 2)).symm.trans <|
      ((Equiv.refl (Fin 2)).prodCongr (binaryEquiv p)).trans <|
        finProdFinEquiv.trans (finCongr (by rw [pow_succ']))

/-- The row numbered `i` (starting at zero) has weight `2^(p - 1 - i)`. -/
theorem binaryEquiv_val (p : ℕ) (w : Fin p → Fin 2) :
    (binaryEquiv p w : ℕ) = ∑ i : Fin p, 2 ^ (p - (i.val + 1)) * (w i : ℕ) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Fin.sum_univ_succ, binaryEquiv]
    change (binaryEquiv p (fun i => w i.succ) : ℕ) + 2 ^ p * (w 0 : ℕ) = _
    rw [ih, add_comm]
    congr 1
    simp

/-- The entire machine seed consists of `p` rows, each containing `K + 1` bits. -/
abbrev MachineSeed (p K : ℕ) := Fin p → RowSeed K

/-- Independent fair seeds for all `p` rows. -/
noncomputable def machineSeedLaw (p K : ℕ) : Measure (MachineSeed p K) :=
  Measure.pi fun _ => rowSeedLaw K

theorem machineSeedLaw_eq_pi (p K : ℕ) :
    machineSeedLaw p K = Measure.pi fun _ => rowSeedLaw K := by
  rw [machineSeedLaw]

instance (p K : ℕ) : IsProbabilityMeasure (machineSeedLaw p K) := by
  rw [machineSeedLaw]
  infer_instance

/-- Every array of the `p * (K + 1)` seed bits has the same probability. -/
theorem machineSeedLaw_singleton {p K : ℕ} (s : MachineSeed p K) :
    machineSeedLaw p K {s} = (2 : ℝ≥0∞)⁻¹ ^ (p * (K + 1)) := by
  simp [machineSeedLaw_eq_pi, rowSeedLaw_eq_pi, ← pow_mul, Nat.mul_comm (K + 1) p]

/-- The finite integer used to compare against the machine threshold. -/
@[expose] def machineJ {p K : ℕ} (e : Fin K → ZMod 2) (s : MachineSeed p K) : Fin (2 ^ p) :=
  binaryEquiv p (fun i => rowBit e (s i))

theorem machineJ_val {p K : ℕ} (e : Fin K → ZMod 2) (s : MachineSeed p K) :
    (machineJ e s : ℕ) = ∑ i : Fin p, 2 ^ (p - (i.val + 1)) * (rowBit e (s i) : ℕ) :=
  binaryEquiv_val p _

/-- Strict integer comparison with a precomputed dyadic cutoff. -/
@[expose] def machineAccept {p K : ℕ} (e : Fin K → ZMod 2) (cutoff : ℕ)
    (s : MachineSeed p K) : Bool := decide ((machineJ e s : ℕ) < cutoff)

@[fun_prop] theorem measurable_machineJ {p K : ℕ} (e : Fin K → ZMod 2) :
    Measurable (machineJ (p := p) e) := measurable_of_finite _

private theorem pi_fair_eq_uniform (p : ℕ) :
    (Measure.pi fun _ : Fin p => fairBit) = Measure.uniformOfFinset Finset.univ := by
  apply Measure.ext_of_singleton
  intro w
  simp [← ENNReal.inv_pow]

private theorem map_machineSeedLaw_rows {p K : ℕ} {α : Type*} [MeasurableSpace α]
    (f : RowSeed K → α) :
    (machineSeedLaw p K).map (fun s i => f (s i)) =
      Measure.pi (fun _ : Fin p => (rowSeedLaw K).map f) := by
  simpa only [machineSeedLaw, Measure.infinitePi_eq_pi] using
    (Measure.infinitePi_map_pi (μ := fun _ : Fin p => rowSeedLaw K)
      (f := fun _ => f) (fun _ => measurable_of_finite _))

/-- The integer for a fixed key is uniform on the full `p`-bit range. -/
theorem map_machineJ {p K : ℕ} (e : Fin K → ZMod 2) :
    (machineSeedLaw p K).map (machineJ e) = Measure.uniformOfFinset Finset.univ := by
  change (machineSeedLaw p K).map (binaryEquiv p ∘ fun s i => rowBit e (s i)) = _
  rw [← Measure.map_map (measurable_of_finite _) (measurable_of_finite _),
    map_machineSeedLaw_rows, map_rowBit, pi_fair_eq_uniform, map_uniform_equiv]

/-- Distinct keys give a uniform pair on the product of the two `p`-bit ranges. -/
theorem map_machineJ_pair {p K : ℕ} {e f : Fin K → ZMod 2} (h : e ≠ f) :
    (machineSeedLaw p K).map (fun s => (machineJ e s, machineJ f s)) =
      (Measure.uniformOfFinset Finset.univ).prod (Measure.uniformOfFinset Finset.univ) := by
  let split := MeasurableEquiv.arrowProdEquivProdArrow (Fin 2) (Fin 2) (Fin p)
  have hs : (Measure.pi fun _ : Fin p => fairBit.prod fairBit).map split =
      (Measure.pi fun _ : Fin p => fairBit).prod (Measure.pi fun _ : Fin p => fairBit) :=
    (measurePreserving_arrowProdEquivProdArrow (Fin 2) (Fin 2) (Fin p)
      (fun _ => fairBit) (fun _ => fairBit)).map_eq
  change (machineSeedLaw p K).map
    (Prod.map (binaryEquiv p) (binaryEquiv p) ∘ split ∘ fun s i =>
      (rowBit e (s i), rowBit f (s i))) = _
  rw [← Measure.map_map (measurable_of_finite _) (measurable_of_finite _),
    ← Measure.map_map split.measurable (measurable_of_finite _),
    map_machineSeedLaw_rows (fun r => (rowBit e r, rowBit f r)), map_rowBit_pair h]
  rw [hs, ← Measure.map_prod_map _ _ (measurable_of_finite _) (measurable_of_finite _),
    pi_fair_eq_uniform, map_uniform_equiv]

/-- The two integer random variables for distinct finite keys are independent. -/
theorem indepFun_machineJ {p K : ℕ} {e f : Fin K → ZMod 2} (h : e ≠ f) :
    IndepFun (machineJ (p := p) e) (machineJ f) (machineSeedLaw p K) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map
    (measurable_machineJ e).aemeasurable (measurable_machineJ f).aemeasurable,
    map_machineJ_pair h, map_machineJ, map_machineJ]

end GDD.Coins
