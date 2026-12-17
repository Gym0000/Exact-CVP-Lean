import ExactCVP.ReleaseDenseCoeffProgram

/-!
# Joint law of the selected coefficient searches

All keys use the same closed program and time function. The law tracks
missing replies as well as present ones. Forgetting the draw and selecting
a coefficient happens only after the cutoff and all retained trials.
-/

namespace CVPRelease.DenseCoeff

open Spec Twice TileRows Truncate
open CVP.Parameters (Schedule block)
open CVP.Recombination (Draw)
open scoped ENNReal

noncomputable section

variable {m n k : ℕ} (c : Schedule) (B : Basis m n) (t t₁ t₂ : Fin m → ℚ) (h : Coeff n)
    (xs ys : List (Coeff n)) (Z₀ : LinftySVP.Algorithm.Program) (T : ℕ → ℕ)

/-- Evaluate the finite signed experiments with the actual boosted oracle. -/
def interpret (n : ℕ) (Z₀ : LinftySVP.Algorithm.Program) (T : ℕ → ℕ) : Interpreter n PMF :=
  fun P bits e => e.eval (Signed.oracle Z₀ T P bits)

/-- The entire distribution of the reply at one key, including errors. -/
def keyLaw (raw : List (Pair n)) (d : Coeff n) : PMF (Option (Coeff n)) :=
  pairsLaw B h t t₁ t₂ (Nat.two_pow_pos (block n)) (selectPairs raw d) ys Z₀ T

/-- The ordered list of replies before the final score comparison. -/
def visits (φ : Draw k n) : PMF (List (Option (Coeff n))) :=
  let raw := hashPairs φ xs
  Split.drawAll (keyLaw B t t₁ t₂ h ys Z₀ T raw) (chosen raw)

/-- The interpreted executable, including the initial uniform bit tape. -/
def law : PMF (Option (Coeff n)) :=
  runWith c B t t₁ t₂ h xs ys (fun r => uniform (Fin r → Bool)) (interpret n Z₀ T)

/-- Analysis records distinguish a timeout from a retained list that
contains no candidates. The dimension is computed from the first list. -/
def records : PMF (Option (Draw (Nat.log 2 xs.length) n × List (Option (Coeff n)))) :=
  cut (denseBudget c 2 n) (charge c B t t₁ t₂ h xs ys) (visits B t t₁ t₂ h xs ys Z₀ T)

private theorem mapM_drawAll {ι α : Type} (f : ι → PMF α) (is : List ι) :
    is.mapM f = Split.drawAll f is := by
  induction is with
  | nil => rw [List.mapM_nil, Split.drawAll]; rfl
  | cons i is ih => rw [List.mapM_cons, ih, Split.drawAll]; rfl

variable (φ : Draw k n)

theorem visitWith_law :
    visitWith B t t₁ t₂ h (hashPairs φ xs) ys (interpret n Z₀ T) =
      visits B t t₁ t₂ h xs ys Z₀ T φ := by
  rw [visitWith, mapM_drawAll]
  rfl

/-- Each position has its own exact marginal, independently of the
accuracy of the solver or of the length of the traversal. -/
theorem visits_slot {i : ℕ} {d : Coeff n} (hi : (chosen (hashPairs φ xs))[i]? = some d) :
    (visits B t t₁ t₂ h xs ys Z₀ T φ).map (fun rs => rs[i]?) =
      (keyLaw B t t₁ t₂ h ys Z₀ T (hashPairs φ xs) d).map some :=
  Split.drawAll_slot _ hi

/-- The joint mass on all keys, with no restriction to successful calls. -/
theorem visits_mass (rs : List (Option (Coeff n)))
    (len : (chosen (hashPairs φ xs)).length = rs.length) :
    visits B t t₁ t₂ h xs ys Z₀ T φ rs =
      ((chosen (hashPairs φ xs)).zipWith (fun d r =>
        keyLaw B t t₁ t₂ h ys Z₀ T (hashPairs φ xs) d r) rs).prod :=
  Split.drawAll_mass _ _ _ len

theorem visits_support (rs : List (Option (Coeff n))) :
    rs ∈ (visits B t t₁ t₂ h xs ys Z₀ T φ).support ↔
      List.Forall₂ (fun d r => r ∈ (keyLaw B t t₁ t₂ h ys Z₀ T (hashPairs φ xs) d).support)
        (chosen (hashPairs φ xs)) rs :=
  Split.drawAll_support _

/-- A success at one fixed slot suffices for the final comparison.
The event includes all nearest coefficients at that slot. -/
theorem visits_dominates {d : Coeff n} (hd : d ∈ chosen (hashPairs φ xs)) :
    (keyLaw B t t₁ t₂ h ys Z₀ T (hashPairs φ xs) d).toOuterMeasure
        {o | ∃ z, o = some z ∧ Nearest B t z} ≤
      (visits B t t₁ t₂ h xs ys Z₀ T φ).toOuterMeasure
        (choose B t ⁻¹' answered {z | Nearest B t z}) := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hd
  let proj := fun rs : List (Option (Coeff n)) => rs[i]?.join
  have marginal : (visits B t t₁ t₂ h xs ys Z₀ T φ).map proj =
      keyLaw B t t₁ t₂ h ys Z₀ T (hashPairs φ xs) d := by
    have eq := congrArg (PMF.map Option.join) (visits_slot B t t₁ t₂ h xs ys Z₀ T φ hi)
    rw [PMF.map_comp, PMF.map_comp] at eq
    exact eq.trans (PMF.map_id _)
  refine marginal_le _ proj _ marginal ?_
  rintro rs _ ⟨z, hz, near⟩
  refine (choose_nearest_iff B t rs).mpr ⟨z, ?_, near⟩
  unfold proj at hz
  cases atSlot : rs[i]? with
  | none => rw [atSlot] at hz; contradiction
  | some r =>
    rw [atSlot] at hz
    exact List.mem_of_getElem? (atSlot.trans (congrArg some hz))

/-- The same branch either makes no calls or runs the full joint law.
This identity needs no geometric or solver assumptions. -/
theorem onDrawWith_law :
    onDrawWith c B t t₁ t₂ h xs ys (interpret n Z₀ T) φ =
      (branch (denseBudget c 2 n) (charge c B t t₁ t₂ h xs ys)
        (visits B t t₁ t₂ h xs ys Z₀ T) φ).map (answerOf (fun _ => choose B t)) := by
  rw [branch, Truncate.gate, ← Meter.limit_eq]
  split
  · rename_i excess
    rw [onDrawWith_timeout _ _ _ _ _ _ _ _ _ _ excess, PMF.pure_map]
    rfl
  · rename_i within
    rw [onDrawWith_keep _ _ _ _ _ _ _ _ _ _ (le_of_not_gt within), visitWith_law, PMF.map_comp]
    rfl

/-- Uniform tape decoding, integer cutoff and score selection together
give exactly the projection of the retained records. -/
theorem law_eq :
    law c B t t₁ t₂ h xs ys Z₀ T =
      (records c B t t₁ t₂ h xs ys Z₀ T).map (answerOf (fun _ => choose B t)) := by
  rw [law, runWith, records, ← cut_from_bits, PMF.map_bind]
  rw [Nat.log2_eq_log_two]
  exact congrArg (PMF.bind _) (funext fun _ => onDrawWith_law ..)

/-- A record is retained exactly when the charge fits and every key
has a supported reply. Equality with the cap is included. -/
theorem records_iff (ψ : Draw (Nat.log 2 xs.length) n) (rs : List (Option (Coeff n))) :
    some (ψ, rs) ∈ (records c B t t₁ t₂ h xs ys Z₀ T).support ↔
      hashGate c B t t₁ t₂ h xs ys ψ = true ∧
      List.Forall₂ (fun d r => r ∈ (keyLaw B t t₁ t₂ h ys Z₀ T (hashPairs ψ xs) d).support)
        (chosen (hashPairs ψ xs)) rs := by
  rw [records, mem_cut_iff, gate_charge, Meter.limit_eq, visits_support]

end

#print axioms interpret
#print axioms keyLaw
#print axioms visits
#print axioms law
#print axioms records
#print axioms mapM_drawAll
#print axioms visitWith_law
#print axioms visits_slot
#print axioms visits_mass
#print axioms visits_support
#print axioms visits_dominates
#print axioms onDrawWith_law
#print axioms law_eq
#print axioms records_iff

end CVPRelease.DenseCoeff
