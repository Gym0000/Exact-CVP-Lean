import ExactCVP.ReleaseDenseCoeffCover

/-!
# Accounting for the integer caller

The charge counts the two input lengths, the raw ordered pairs, and the
actual scheduled block triples at the integer tile price. It is a count
bound for the reference procedure. It does not assign a RAM running time
to list operations or to the arithmetic of the caller.
-/

namespace CVPRelease.DenseCoeff

open Spec Twice TileRows Truncate Finset
open CVP CVP.ListCard CVP.FixedMoves CVP.Parameters CVP.SameCode CVP.MoveGeometry CVP.Sumset
open CVP.Recombination (Draw covers perimeter)
open scoped Classical

variable {m n k : ℕ} {c : Schedule} {B : Basis m n} {t t₁ t₂ : Fin m → ℚ}
    {h : Coeff n} {xs ys : List (Coeff n)}

local notation "U₁" => residuals B (shifted B t₁ h) xs
local notation "U₂" => residuals B (shifted B t₂ h) ys

/-- The tile count in the gate is the sum of the lengths of the actual
schedules used by the calls, including zero for an empty side. -/
theorem charge_schedule (c : Schedule) (B : Basis m n) (t t₁ t₂ : Fin m → ℚ)
    (h : Coeff n) (xs ys : List (Coeff n)) (φ : Draw k n) :
    let raw := hashPairs φ xs
    let C := prepare B t t₁ t₂
    charge c B t t₁ t₂ h xs ys φ = xs.length + ys.length + raw.length +
      Meter.tile c n * ((chosen raw).map fun d =>
        let ps := selectPairs raw d
        (Split.schedule (keepRows (C.midRow h) ps).length (keepRows C.diffRow ps).length
          ys.length (2 ^ block n)).length).sum := by
  intro raw C
  rw [charge, tasks_eq_sum]
  rfl

/-- Changing the dependent index of a draw does not change its price. -/
private theorem price_transport {l : ℕ} (e : k = l) (φ : Draw k n)
    (coord : groupOf B ≃+ Coeff n) (u : Ambient m) (U V : Finset (Ambient m))
    (f a b : ℕ) :
    drawPrice coord u U V f a b (e ▸ φ : Draw l n) = drawPrice coord u U V f a b φ := by
  subst l
  rfl

/-- Identify the actual integer charge using both equalities of
`hash_counts`. Only the index of the same draw is transported. -/
theorem charge_eq_price (c : Schedule) (place : Placement t t₁ t₂)
    (ind : LinearIndependent ℚ B.col) (nx : xs.Nodup) (ny : ys.Nodup)
    (φ : Draw (Nat.log 2 xs.length) n) :
    charge c B t t₁ t₂ h xs ys φ =
      drawPrice (coordinates B ind) (origin (shifted B t₁ h)) U₁ U₂
        (#U₁ + #U₂) 1 (Meter.tile c n) φ := by
  have card₁ := residuals_card_of_nodup B (shifted B t₁ h) ind nx
  have card₂ := residuals_card_of_nodup B (shifted B t₂ h) ind ny
  let e := congrArg (Nat.log 2) card₁.symm
  let ψ : Draw (Nat.log 2 #U₁) n := e ▸ φ
  obtain ⟨pairs, blocks⟩ := hash_counts place ind h nx ny φ
  refine Eq.trans ?_ (price_transport e φ (coordinates B ind) _ U₁ U₂ _ _ _)
  rw [drawPrice, priceOfCounts, one_mul]
  change _ = #U₁ + #U₂ + pairCount (coordinates B ind) (origin (shifted B t₁ h)) U₁ ψ +
    Meter.tile c n * Meter.blocks (coordinates B ind) U₁ U₂ ψ
  rw [← pairs, ← blocks, card₁, card₂]
  rfl

/-- The retained support uses exactly the geometric price of this draw
and the complete law on all its visited keys. -/
theorem records_price_iff (c : Schedule) (place : Placement t t₁ t₂)
    (ind : LinearIndependent ℚ B.col) (nx : xs.Nodup) (ny : ys.Nodup)
    (Z₀ : LinftySVP.Algorithm.Program) (T : ℕ → ℕ)
    (φ : Draw (Nat.log 2 xs.length) n) (rs : List (Option (Coeff n))) :
    some (φ, rs) ∈ (records c B t t₁ t₂ h xs ys Z₀ T).support ↔
      drawPrice (coordinates B ind) (origin (shifted B t₁ h)) U₁ U₂
        (#U₁ + #U₂) 1 (Meter.tile c n) φ ≤ 16 * denseBudget c 2 n ∧
      rs ∈ (visits B t t₁ t₂ h xs ys Z₀ T φ).support := by
  have gate := hashGate_iff c place ind h nx ny φ
  dsimp only at gate
  rw [records_iff, gate, visits_support]

/-- The geometric additive map is the original input matrix on integer
coefficients. Its range requires no extra lattice hypothesis. -/
theorem input_range (B : Basis m n) :
    ((groupOf B).subtype.comp (embed B)).range = groupOf B := by
  ext x
  rfl

variable {ρ δ D a : ℝ} {S : Finset (Ambient m)} {p u v : Ambient m}

/-- Half coverage and the average charge bound at the list-sized draw
dimension. The coefficient two and the tile fee come from the integer
meter. No external constants or auxiliary pricing premises are required. -/
theorem accounting (sched : Fits c ρ δ) (place : Placement t t₁ t₂)
    (ind : LinearIndependent ℚ B.col) (nx : xs.Nodup) (ny : ys.Nodup)
    (e : Endpoints (groupOf B) U₁ U₂ D a)
    (hu : ParityTable (groupOf B) u U₁) (hv : ParityTable (groupOf B) v U₂)
    (hp : p ∈ U₁) (cell : ∀ x ∈ U₁, Cell (groupOf B) 3 x)
    (short : ShortCover (groupOf B) a (2 ^ hot c n) S) (ha : 0 ≤ a)
    (len : #U₁ ≤ 2 ^ limit n) (len' : #U₂ ≤ 2 ^ limit n)
    (dense : 2 ^ n < #U₁ * #U₂ * 2 ^ hot c n)
    (side : (perimeter U₁ : ℝ) * #U₂ ≤
      2 * (3 : ℝ) ^ ((n : ℝ) / 2) * (2 : ℝ) ^ hot c n * #U₁) :
    Accounting (Ω := Draw (Nat.log 2 xs.length) n) (denseBudget c 2 n)
      (charge c B t t₁ t₂ h xs ys) (covers (coordinates B ind) U₁ p) := by
  have fee : (Meter.tile c n : ℝ) ≤ ((2 : ℕ) : ℝ) * ((2 ^ block n : ℕ) : ℝ) ^ (3 - theta c) := by
    simpa only [Nat.cast_ofNat] using (Meter.tile_bounds c n (by have := sched.hmin; omega)).2
  let price := fun j => drawPrice (k := j) (coordinates B ind) (origin (shifted B t₁ h))
    U₁ U₂ (#U₁ + #U₂) 1 (Meter.tile c n)
  -- The integer hash uses the input basis. Parity separation is invariant
  -- under replacing the supplied translate origin by this canonical one.
  have first : ParityTable (groupOf B) (origin (shifted B t₁ h)) U₁ :=
    ⟨TileRows.translated B _ xs, hu.separated⟩
  have acc : Accounting (denseBudget c 2 n) (price (Nat.log 2 #U₁))
      (covers (coordinates B ind) U₁ p) :=
    dense_accounting sched _ (input_range B) (coordinates B ind) e first hv hp cell short ha
      len len' dense side le_rfl (fixed := #U₁ + #U₂) (pairFee := 1)
      (by omega) (by decide) fee _ (fun _ => le_rfl)
  have eq : charge (k := Nat.log 2 xs.length) c B t t₁ t₂ h xs ys = price (Nat.log 2 xs.length) :=
    funext (charge_eq_price (h := h) c place ind nx ny)
  rw [residuals_card_of_nodup B _ ind nx] at acc
  rw [eq]
  exact acc

#print axioms charge_schedule
#print axioms price_transport
#print axioms charge_eq_price
#print axioms records_price_iff
#print axioms input_range
#print axioms accounting

end CVPRelease.DenseCoeff
