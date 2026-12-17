import ExactCVP.ReleaseTileRows
import ExactCVP.ReleaseTiny
import ExactCVP.ReleaseTruncate
import ExactCVP.ReleaseMeter
import ExactCVP.ReleaseDenseCoeffAccounting
import ExactCVP.ReleaseDenseCoeffSupport

/-!
# Dense coefficient search for the original rectangular CVP instance

* `runWith` reads a bit tape, performs the bucket join and tests the integer
  gate before visiting any key. `law` interprets that same caller with one
  closed solver and time function. `law_eq` identifies its full distribution.
* `covered_key` locates one useful scheduled block in the original join.
  `visits_success` follows the whole event of a nearest reply at that key.
* `accounting` derives half coverage and an average charge bound from the
  upstream geometric hypotheses. `dense_coeff` combines them with the
  coefficient trials and gives success probability at least 7/24.
* `dense_of_endpoints` also accepts the geometric upper bound on the
  witness norm. `law_none_iff` and `records_timeout_mass` distinguish an
  empty result from a timeout.

The charge is the integer meter for pairs and scheduled blocks. Host list
manipulation and arithmetic have no physical cost claim here.
-/

namespace CVPRelease.DenseCoeff

open Spec Twice TileRows Truncate Finset
open CVP CVP.ListCard CVP.FixedMoves CVP.Parameters CVP.SameCode CVP.MoveGeometry CVP.Sumset
open CVP.Recombination (Draw covers perimeter)
open scoped Classical ENNReal

variable {m n : ℕ} {c : Schedule} {B : Basis m n} {t t₁ t₂ : Fin m → ℚ}
    {h z : Coeff n} {xs ys : List (Coeff n)} {p y : Ambient m}
    {Z₀ : LinftySVP.Algorithm.Program} {T : ℕ → ℕ}

local notation "U₁" => residuals B (shifted B t₁ h) xs
local notation "U₂" => residuals B (shifted B t₂ h) ys
local notation "HashSpace" => Draw (Nat.log 2 xs.length) n

/-- The probability bound under the two aggregate counting estimates.
The final event is on optional integer coefficients of the original basis. -/
theorem success_of_accounting (place : Placement t t₁ t₂) (ind : LinearIndependent ℚ B.col)
    (nx : xs.Nodup) (calls : Signed.Calls Z₀ T) (hy : y ∈ U₂)
    (near : Nearest B t z) (eq : p + y = residual B t z)
    (acc : Accounting (Ω := HashSpace) (denseBudget c 2 n) (charge c B t t₁ t₂ h xs ys)
      (covers (coordinates B ind) U₁ p)) :
    (7 : ℝ≥0∞) / 24 ≤ (law c B t t₁ t₂ h xs ys Z₀ T).toOuterMeasure
      {o | ∃ r, o = some r ∧ Nearest B t r} := by
  have hit := acc.answers (visits B t t₁ t₂ h xs ys Z₀ T) (fun _ => choose B t)
    {r | Nearest B t r} (by
      intro φ cover
      have bound := visits_success place ind nx calls hy near eq cover
      simpa only [ENNReal.toReal_div, ENNReal.toReal_ofNat] using
        ENNReal.toReal_mono (event_ne_top _ _) bound)
  have event : {o | ∃ r, o = some r ∧ Nearest B t r} = answered {r | Nearest B t r} := by
    ext o
    exact exists_congr fun _ => and_comm
  rw [event, law_eq, ← ENNReal.toReal_le_toReal (by finiteness) (event_ne_top _ _),
    ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat]
  exact hit

/-- If the upper bound on the designated pair reaches the lower
endpoint, its sum represents a nearest coefficient. Both half-shifts
are included. No choice of a closest coefficient is needed as input. -/
theorem nearest_of_endpoints {D a : ℝ} (place : Placement t t₁ t₂)
    (e : Endpoints (groupOf B) U₁ U₂ D a) (hp : p ∈ U₁) (hy : y ∈ U₂)
    (best : ‖p + y‖ ^ 2 ≤ D) :
    ∃ z, Nearest B t z ∧ p + y = residual B t z := by
  obtain ⟨r, _, er⟩ := (mem_shifted B t₁ h).mp hp
  obtain ⟨s, _, es⟩ := (mem_shifted B t₂ h).mp hy
  let z := r + s + h
  have eq : p + y = residual B t z := by
    have rep := recombine B h place.sum (a := r) (a' := r) rfl s
    rw [recover_self, W, Z, Recombination.mid_add, er] at rep
    exact (congrArg (p + ·) es.symm).trans rep
  refine ⟨z, ?_, eq⟩
  intro w
  have diff : residual B t w - residual B t z ∈ groupOf B := by
    refine ⟨w - z, ?_⟩
    rw [point_sub, FixedMoves.residual, FixedMoves.residual, sub_sub_sub_cancel_right]
  have lower := (e.lower _ hp _ hy _ diff).1
  rw [eq, add_sub_cancel, norm_residual_sq] at lower
  rw [eq, norm_residual_sq] at best
  exact_mod_cast best.trans lower

section Dense

variable {ρ δ D a : ℝ} {S : Finset (Ambient m)} {u v : Ambient m}
    (sched : Fits c ρ δ) (place : Placement t t₁ t₂) (ind : LinearIndependent ℚ B.col)
    (nx : xs.Nodup) (ny : ys.Nodup)
    (e : Endpoints (groupOf B) (residuals B (shifted B t₁ h) xs)
      (residuals B (shifted B t₂ h) ys) D a)
    (hu : ParityTable (groupOf B) u (residuals B (shifted B t₁ h) xs))
    (hv : ParityTable (groupOf B) v (residuals B (shifted B t₂ h) ys))
    (hp : p ∈ residuals B (shifted B t₁ h) xs)
    (cell : ∀ x ∈ residuals B (shifted B t₁ h) xs, Cell (groupOf B) 3 x)
    (short : ShortCover (groupOf B) a (2 ^ hot c n) S) (ha : 0 ≤ a)
    (len : #(residuals B (shifted B t₁ h) xs) ≤ 2 ^ limit n)
    (len' : #(residuals B (shifted B t₂ h) ys) ≤ 2 ^ limit n)
    (dense : 2 ^ n < #(residuals B (shifted B t₁ h) xs) *
      #(residuals B (shifted B t₂ h) ys) * 2 ^ hot c n)
    (side : (perimeter (residuals B (shifted B t₁ h) xs) : ℝ) * #(residuals B (shifted B t₂ h) ys) ≤
      2 * (3 : ℝ) ^ ((n : ℝ) / 2) * (2 : ℝ) ^ hot c n * #(residuals B (shifted B t₁ h) xs))

include sched place ind nx ny e hu hv hp cell short ha len len' dense side

/-- The charge and timeout bounds are independent of solver correctness.
A timeout is the missing record, separate from a missing coefficient in
a retained record. There is no conditioning or rejection sampling. -/
theorem dense_timeout (Z₀ : LinftySVP.Algorithm.Program) (T : ℕ → ℕ) :
    let cost := charge (k := Nat.log 2 xs.length) c B t t₁ t₂ h xs ys
    let log := records c B t t₁ t₂ h xs ys Z₀ T
    (∑ φ, cost φ) ≤ Fintype.card HashSpace * denseBudget c 2 n ∧
    (log none).toReal ≤ 1 / 16 ∧
    ∀ φ rs, some (φ, rs) ∈ log.support ↔
      cost φ ≤ Meter.limit c n ∧ rs ∈ (visits B t t₁ t₂ h xs ys Z₀ T φ).support := by
  have acc := accounting sched place ind nx ny e hu hv hp cell short ha len len' dense side
  refine ⟨acc.total, timeout_le _ acc.total, ?_⟩
  intro φ rs
  rw [Meter.limit_eq]
  exact mem_cut_iff _ _ _ _ _

/-- With one fixed nearest residual split across the two shifted tables,
the integer caller returns a nearest coefficient with probability at least
7/24. Any tied nearest coefficient counts. Every retained record, including
errors, has charge at most the cap, and equality retains its entire law. -/
theorem dense_coeff (calls : Signed.Calls Z₀ T) (hy : y ∈ U₂)
    (near : Nearest B t z) (eq : p + y = residual B t z) :
    (7 : ℝ≥0∞) / 24 ≤ (law c B t t₁ t₂ h xs ys Z₀ T).toOuterMeasure
        {o | ∃ r, o = some r ∧ Nearest B t r} ∧
    (records c B t t₁ t₂ h xs ys Z₀ T none).toReal ≤ 1 / 16 ∧
    ∀ φ rs, some (φ, rs) ∈ (records c B t t₁ t₂ h xs ys Z₀ T).support ↔
      charge c B t t₁ t₂ h xs ys φ ≤ Meter.limit c n ∧
      rs ∈ (visits B t t₁ t₂ h xs ys Z₀ T φ).support := by
  have acc := accounting sched place ind nx ny e hu hv hp cell short ha len len' dense side
  exact ⟨success_of_accounting place ind nx calls hy near eq acc,
    (dense_timeout sched place ind nx ny e hu hv hp cell short ha len len' dense side Z₀ T).2⟩

/-- The same coefficient guarantee from the endpoint inequality used in
the geometric signed search, with no edge or block fee premises. -/
theorem dense_of_endpoints (calls : Signed.Calls Z₀ T) (hy : y ∈ U₂)
    (best : ‖p + y‖ ^ 2 ≤ D) :
    (7 : ℝ≥0∞) / 24 ≤ (law c B t t₁ t₂ h xs ys Z₀ T).toOuterMeasure
      {o | ∃ r, o = some r ∧ Nearest B t r} := by
  obtain ⟨z, near, eq⟩ := nearest_of_endpoints place e hp hy best
  exact (dense_coeff sched place ind nx ny e hu hv hp cell short ha len len' dense side
    calls hy near eq).1

end Dense

#print axioms runWith
#print axioms law
#print axioms law_eq
#print axioms success_of_accounting
#print axioms nearest_of_endpoints
#print axioms dense_timeout
#print axioms dense_coeff
#print axioms dense_of_endpoints

end CVPRelease.DenseCoeff
