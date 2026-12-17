import ExactCVP.ReleaseTwiceReps
import ExactCVP.ReleaseTwiceSearch

/-!
# Solving one group from the original coefficient lists

The optional result handles empty lists. All witnesses used below are
analysis data. In particular the program never needs a closest point,
a real coordinate or a quotient-group equality test.
-/

namespace CVPRelease.Twice

open Spec CVP.FixedMoves CVP.ListCard CVPBase.Distance
open CVP.Checks.AVW.Minimum (Coord)
open scoped ENNReal

variable {m n T : ℕ} (B : Basis m n) (h : Coeff n) {t t₁ t₂ : Fin m → ℚ}
  {solver : LinftySVP.Algorithm.Program} {τ : ℕ → ℕ}

private theorem scaled_injective {x y : Ambient m} {u v : Fin m → ℤ}
    (hx : ∀ i, (u i : ℝ) = (2 * (denominator B t : ℝ)) * x i)
    (hy : ∀ i, (v i : ℝ) = (2 * (denominator B t : ℝ)) * y i)
    (eq : u = v) : x = y := by
  have hd := denominator_pos B t
  apply PiLp.ext
  intro i
  apply mul_left_cancel₀ (show 2 * (denominator B t : ℝ) ≠ 0 by positivity)
  rw [← hx, ← hy, eq]

/-- Preserve a nearest witness through independent row deduplication.
Neither source pair needs to be the one kept by the other table. -/
theorem rectangle_represents (place : Placement t t₁ t₂) {ps : List (Pair n)}
    {ys : List (Coeff n)} {d : Coeff n} (labels : ∀ p ∈ ps, label p.1 p.2 = d)
    {p q : Pair n} {b z : Coeff n} (hp : p ∈ ps) (hq : q ∈ ps) (hb : b ∈ ys)
    (near : Nearest B t z)
    (eq : W B t₁ h p.1 p.2 + Z B t₁ h q.1 q.2 + V B t₂ h b = CVP.FixedMoves.residual B t z) :
    let C := prepare B t t₁ t₂
    ∀ hu hv hw, (C.rectangle h ps ys hu hv hw).Represents h B t := by
  intro C hu hv hw
  obtain ⟨i, hi⟩ := keepRows_cover (C.midRow h) hp
  obtain ⟨j, hj⟩ := keepRows_cover C.diffRow hq
  obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hb
  let R := C.rectangle h ps ys hu hv hw
  have wi : W B t₁ h (R.midPair i).1 (R.midPair i).2 = W B t₁ h p.1 p.2 :=
    scaled_injective B (W'_real B h place _ _) (W'_real B h place _ _) hi
  have zj : Z B t₁ h (R.diffPair j).1 (R.diffPair j).2 = Z B t₁ h q.1 q.2 :=
    scaled_injective B (t := t) (Z'_real B h (t₂ := t₂) _ _) (Z'_real B h (t₂ := t₂) _ _) hj
  apply R.represents_of_residual h B place.sum (C.rectangle_compatible h labels hu hv hw)
    (i,j,k) near
  rw [wi, zj]
  exact eq

/-- Executable caller on one arbitrary list of pairs and a second list.
An empty rectangle returns no result and makes no calls. -/
def runPairsWith (t t₁ t₂ : Fin m → ℚ) (hT : 0 < T)
    (ps : List (Pair n)) (ys : List (Coeff n)) {M : Type → Type} [Monad M]
    (draw : ∀ P : ℕ, ℕ → Walk.Experiment P (Option (Coord T)) → M (Option (Coord T))) :
    M (Option (Coeff n)) :=
  let C := prepare B t t₁ t₂
  if hu : 0 < (keepRows (C.midRow h) ps).length then
    if hv : 0 < (keepRows C.diffRow ps).length then
      if hw : 0 < ys.length then
        some <$> (C.rectangle h ps ys hu hv hw).runWith h B t t₁ t₂ hT draw
      else pure none
    else pure none
  else pure none

/-- Probability model for the very same reference procedure. -/
noncomputable def pairsLaw (t t₁ t₂ : Fin m → ℚ) (hT : 0 < T)
    (ps : List (Pair n)) (ys : List (Coeff n)) (solver : LinftySVP.Algorithm.Program)
    (τ : ℕ → ℕ) : PMF (Option (Coeff n)) :=
  runPairsWith B h t t₁ t₂ hT ps ys (M := PMF) (fun P k e => e.eval (Signed.oracle solver τ P k))

theorem pairs_success (hT : 0 < T) (calls : Signed.Calls solver τ) (place : Placement t t₁ t₂)
    {ps : List (Pair n)} {ys : List (Coeff n)} {d : Coeff n}
    (labels : ∀ p ∈ ps, label p.1 p.2 = d)
    {p q : Pair n} {b z : Coeff n} (hp : p ∈ ps) (hq : q ∈ ps) (hb : b ∈ ys)
    (near : Nearest B t z)
    (eq : W B t₁ h p.1 p.2 + Z B t₁ h q.1 q.2 + V B t₂ h b = CVP.FixedMoves.residual B t z) :
    (2 : ℝ≥0∞) / 3 ≤ (pairsLaw B h t t₁ t₂ hT ps ys solver τ).toOuterMeasure
      {out | ∃ r, out = some r ∧ Nearest B t r} := by
  let C := prepare B t t₁ t₂
  have hu := keepRows_pos (C.midRow h) hp
  have hv := keepRows_pos C.diffRow hq
  have hw := List.length_pos_of_mem hb
  let R := C.rectangle h ps ys hu hv hw
  have hit := rectangle_represents B h place labels hp hq hb near eq hu hv hw
  have win := R.success h B hT calls place (C.rectangle_compatible h labels hu hv hw) hit
  have law : pairsLaw B h t t₁ t₂ hT ps ys solver τ =
      (R.law h B t t₁ t₂ hT solver τ).map some := by
    unfold pairsLaw runPairsWith
    dsimp only
    rw [dite_eq_left hu, dite_eq_left hv, dite_eq_left hw, Tables.runWith_law]
    rfl
  rw [law, PMF.toOuterMeasure_map_apply]
  exact win.trans ((R.law h B t t₁ t₂ hT solver τ).toOuterMeasure.mono
    (fun r hr => ⟨r, rfl, hr⟩))

open scoped Classical in
/-- Direct use of a witness in the W and Z finsets of the list bridge.
The seed only specifies which digit group to examine. -/
theorem group_success (hT : 0 < T) (calls : Signed.Calls solver τ) (place : Placement t t₁ t₂)
    (ind : LinearIndependent ℚ B.col) {xs ys : List (Coeff n)} {a a' z : Coeff n}
    {x y v : Ambient m}
    (hx : x ∈ CVP.Recombination.W (groupOf B) (residuals B (shifted B t₁ h) xs)
      (groupTag B t₁ h a a'))
    (hy : y ∈ CVP.Recombination.Z (groupOf B) (residuals B (shifted B t₁ h) xs)
      (groupTag B t₁ h a a'))
    (hv : v ∈ residuals B (shifted B t₂ h) ys)
    (near : Nearest B t z) (eq : x + y + v = CVP.FixedMoves.residual B t z) :
    (2 : ℝ≥0∞) / 3 ≤
      (pairsLaw B h t t₁ t₂ hT (pairs xs (label a a')) ys solver τ).toOuterMeasure
        {out | ∃ r, out = some r ∧ Nearest B t r} := by
  obtain ⟨p, hp, rfl⟩ := (mem_W_iff B t₁ h ind).mp hx
  obtain ⟨q, hq, rfl⟩ := (mem_Z_iff B t₁ h ind).mp hy
  obtain ⟨b, hb, rfl⟩ := (mem_shifted B t₂ h).mp hv
  exact pairs_success B h hT calls place (d := label a a')
    (fun _ hm => (mem_selectPairs.mp hm).2) hp hq hb near eq

#print axioms rectangle_represents
#print axioms runPairsWith
#print axioms pairsLaw
#print axioms pairs_success
#print axioms group_success

end CVPRelease.Twice
