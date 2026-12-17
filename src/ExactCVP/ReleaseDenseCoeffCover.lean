import ExactCVP.ReleaseDenseCoeffLaw

/-!
# From a covered residual to one successful coefficient trial

The quotient label obtained from coverage has a preimage in the actual
join. The two entries providing its midpoint and half-difference may be
different. Their indices, the useful key and the useful signed block are
existential witnesses in the proof.
-/

namespace CVPRelease.DenseCoeff

open Spec Twice TileRows CVP.FixedMoves CVP.ListCard
open CVP.Recombination (Draw covers)
open CVP.Parameters (block)
open scoped Classical Pointwise ENNReal

variable {m n k : ℕ} {B : Basis m n} {t t₁ t₂ : Fin m → ℚ} {h z : Coeff n}
    {xs ys : List (Coeff n)} {p y : Ambient m} {φ : Draw k n}
    {Z₀ : LinftySVP.Algorithm.Program} {T : ℕ → ℕ}

/-- Replace the geometric cover by occurrences in a single actual
integer fiber. No assumption on the order of the bucket join is needed. -/
theorem covered_fiber (ind : LinearIndependent ℚ B.col) (nx : xs.Nodup)
    (cover : covers (coordinates B ind) (residuals B (shifted B t₁ h) xs) p φ) :
    let raw := hashPairs φ xs
    ∃ d ∈ chosen raw, ∃ r ∈ selectPairs raw d, ∃ s ∈ selectPairs raw d,
      W B t₁ h r.1 r.2 + Z B t₁ h s.1 s.2 = p := by
  intro raw
  have ok := hashPairs_matched φ t₁ h ind nx
  obtain ⟨i, hi, mem⟩ := cover
  obtain ⟨d, hd, rfl⟩ := (ok.chosen_bijOn ind).surjOn hi
  have chosen_d : d ∈ chosen raw := List.mem_toFinset.mp hd
  obtain ⟨w, hw, v, hv, sum⟩ := Finset.mem_add.mp mem
  obtain ⟨r, hr, er⟩ := (mem_W_iff B t₁ h ind (a := d) (a' := 0)).mp hw
  obtain ⟨s, hs, es⟩ := (mem_Z_iff B t₁ h ind (a := d) (a' := 0)).mp hv
  rw [chosen_normal chosen_d] at hr hs
  refine ⟨d, chosen_d, r, (ok.mem_fiber chosen_d r).mpr hr, s,
    (ok.mem_fiber chosen_d s).mpr hs, ?_⟩
  rw [er, es, sum]

/-- A scheduled block and a lifted reply of that block, fixed before
seeing the outcome of any signed experiment in the rectangle. -/
def FixedTrial {u v w N : ℕ} (S : Split.Search u v w N)
    (Z₀ : LinftySVP.Algorithm.Program) (T : ℕ → ℕ)
    (good : Set (CVP.Checks.AVW.Vectors.TripleIndex u v w)) : Prop :=
  ∃ g ∈ Split.schedule u v w N, ∃ q ∈ good, (2 : ℝ≥0∞) / 3 ≤ S.trial Z₀ T g (some q)

theorem fixedTrial_of_guarantee {u v w N : ℕ} {S : Split.Search u v w N}
    {good : Set (CVP.Checks.AVW.Vectors.TripleIndex u v w)}
    (cert : S.Guarantee Z₀ T good) : FixedTrial S Z₀ T good :=
  cert.fixed

/-- The fixed trial belongs to the rectangle built from the two
independently deduplicated row lists, with the original second list. -/
def UsefulBlock (B : Basis m n) (t t₁ t₂ : Fin m → ℚ) (h : Coeff n)
    (ps : List (Pair n)) (ys : List (Coeff n)) (Z₀ : LinftySVP.Algorithm.Program)
    (T : ℕ → ℕ) : Prop :=
  let C := prepare B t t₁ t₂
  ∃ (hu : 0 < (keepRows (C.midRow h) ps).length) (hv : 0 < (keepRows C.diffRow ps).length)
    (hw : 0 < ys.length),
    let R := C.rectangle h ps ys hu hv hw
    let S := R.search h B t t₁ t₂ (Nat.two_pow_pos (block n))
    FixedTrial S Z₀ T {q | Nearest B t (R.decode h q)}

/-- The same key both contains a useful scheduled block and succeeds
under the actual optional coefficient law. There is no constraint on
the other keys' answers. -/
theorem covered_key (place : Placement t t₁ t₂) (ind : LinearIndependent ℚ B.col)
    (nx : xs.Nodup) (calls : Signed.Calls Z₀ T)
    (hy : y ∈ residuals B (shifted B t₂ h) ys)
    (near : Nearest B t z) (eq : p + y = residual B t z)
    (cover : covers (coordinates B ind) (residuals B (shifted B t₁ h) xs) p φ) :
    let raw := hashPairs φ xs
    ∃ d ∈ chosen raw, UsefulBlock B t t₁ t₂ h (selectPairs raw d) ys Z₀ T ∧
      (2 : ℝ≥0∞) / 3 ≤ (keyLaw B t t₁ t₂ h ys Z₀ T raw d).toOuterMeasure
        {o | ∃ a, o = some a ∧ Nearest B t a} := by
  intro raw
  obtain ⟨d, hd, r, hr, s, hs, sum⟩ := covered_fiber ind nx cover
  obtain ⟨b, hb, eb⟩ := (mem_shifted B t₂ h).mp hy
  let ps := selectPairs raw d
  have labels : ∀ a ∈ ps, label a.1 a.2 = d := fun _ ha => (mem_selectPairs.mp ha).2
  have rep : W B t₁ h r.1 r.2 + Z B t₁ h s.1 s.2 + V B t₂ h b = residual B t z :=
    (congrArg₂ (· + ·) sum eb).trans eq
  let side := Nat.two_pow_pos (block n)
  refine ⟨d, hd, ?_, pairs_success B h side calls place labels hr hs hb near rep⟩
  let C := prepare B t t₁ t₂
  have hu := keepRows_pos (C.midRow h) hr
  have hv := keepRows_pos C.diffRow hs
  have hw := List.length_pos_of_mem hb
  let R := C.rectangle h ps ys hu hv hw
  have hit := rectangle_represents B h place labels hr hs hb near rep hu hv hw
  have compat := C.rectangle_compatible h (ys := ys) labels hu hv hw
  exact ⟨hu, hv, hw, fixedTrial_of_guarantee (R.guarantee h B side calls place compat hit)⟩

/-- One covered key gives two-thirds success after the complete traversal.
The chosen witness need not be the coefficient returned on a tie. -/
theorem visits_success (place : Placement t t₁ t₂) (ind : LinearIndependent ℚ B.col)
    (nx : xs.Nodup) (calls : Signed.Calls Z₀ T)
    (hy : y ∈ residuals B (shifted B t₂ h) ys)
    (near : Nearest B t z) (eq : p + y = residual B t z)
    (cover : covers (coordinates B ind) (residuals B (shifted B t₁ h) xs) p φ) :
    (2 : ℝ≥0∞) / 3 ≤ (visits B t t₁ t₂ h xs ys Z₀ T φ).toOuterMeasure
      (choose B t ⁻¹' Truncate.answered {a | Nearest B t a}) := by
  obtain ⟨_, hd, _, hit⟩ := covered_key place ind nx calls hy near eq cover
  exact hit.trans (visits_dominates B t t₁ t₂ h xs ys Z₀ T φ hd)

#print axioms covered_fiber
#print axioms FixedTrial
#print axioms fixedTrial_of_guarantee
#print axioms UsefulBlock
#print axioms covered_key
#print axioms visits_success

end CVPRelease.DenseCoeff
