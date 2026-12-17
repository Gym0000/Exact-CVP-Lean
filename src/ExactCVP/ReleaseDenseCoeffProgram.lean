import ExactCVP.ReleaseTileRows
import ExactCVP.ReleaseTiny
import ExactCVP.ReleaseTruncate
import ExactCVP.ReleaseMeter

/-!
# Guarded coefficient search

The caller takes a source of bit tapes and an interpreter for signed
experiments. A single tape determines both the matrix and the offset.
The join, row counter, search and final comparison use the original
coefficient lists. No geometric witness enters the caller.
-/

namespace CVPRelease.DenseCoeff

open Spec Twice TileRows
open CVP.Parameters (Schedule block)
open CVP.Recombination (Draw)
open CVP.Checks.AVW.Minimum (Coord)

variable {m n k : ℕ} {M : Type → Type} [Monad M]

/-- Every signed experiment in this search has the same unpadded side. -/
abbrev Interpreter (n : ℕ) (M : Type → Type) :=
  ∀ P : ℕ, ℕ → Walk.Experiment P (Option (Coord (Nat.pow 2 (block n)))) →
    M (Option (Coord (Nat.pow 2 (block n))))

/-- Ignore absent replies and minimize the original rational squared score.
An empty set of candidates gives no answer. -/
def choose (B : Basis m n) (t : Fin m → ℚ) (rs : List (Option (Coeff n))) : Option (Coeff n) :=
  Tiny.pick B t (rs.filterMap id)

/-- Visit the occupied keys in order. Each call builds its two row tables
from the whole matching fiber. The call handles empty sides internally. -/
def visitWith (B : Basis m n) (t t₁ t₂ : Fin m → ℚ) (h : Coeff n)
    (raw : List (Pair n)) (ys : List (Coeff n)) (draw : Interpreter n M) :
    M (List (Option (Coeff n))) :=
  (chosen raw).mapM fun d =>
    runPairsWith B h t t₁ t₂ (Nat.two_pow_pos (block n)) (selectPairs raw d) ys draw

/-- Integer charge in the units of the dense count test. This expression
is for accounting. The gate can reject on the pair count alone. -/
def charge (c : Schedule) (B : Basis m n) (t t₁ t₂ : Fin m → ℚ) (h : Coeff n)
    (xs ys : List (Coeff n)) (φ : Draw k n) : ℕ :=
  let raw := hashPairs φ xs
  xs.length + ys.length + raw.length +
    Meter.tile c n * tasks (prepare B t t₁ t₂) h ys.length (Nat.pow 2 (block n)) raw

/-- Compute the ordered join once. Only an accepted draw starts the
traversal, even when an interpreter has effects beyond randomness. -/
def onDrawWith (c : Schedule) (B : Basis m n) (t t₁ t₂ : Fin m → ℚ) (h : Coeff n)
    (xs ys : List (Coeff n)) (draw : Interpreter n M) (φ : Draw k n) : M (Option (Coeff n)) :=
  let raw := hashPairs φ xs
  if TileRows.gate c (prepare B t t₁ t₂) h xs.length ys.length raw then
    choose B t <$> visitWith B t t₁ t₂ h raw ys draw
  else pure none

/-- Draw exactly the matrix bits and the common offset bits, then run
the guarded search. Both zero rows and zero columns are allowed. -/
def runWith (c : Schedule) (B : Basis m n) (t t₁ t₂ : Fin m → ℚ) (h : Coeff n)
    (xs ys : List (Coeff n)) (tape : ∀ r : ℕ, M (Fin r → Bool)) (draw : Interpreter n M) :
    M (Option (Coeff n)) :=
  let rows := xs.length.log2
  tape (rows * n + rows) >>= fun bits =>
    onDrawWith c B t t₁ t₂ h xs ys draw (Truncate.readDraw (k := rows) bits)

section Selection

open CVPBase.Distance CVP.Candidates

variable (B : Basis m n) (t : Fin m → ℚ) (rs : List (Option (Coeff n)))

/-- The scan either saw only missing replies, or selected an actual reply
with score at most that of every other present reply. -/
theorem choose_spec :
    (choose B t rs = none ∧ ∀ r ∈ rs, r = none) ∨
    ∃ z, choose B t rs = some z ∧ some z ∈ rs ∧
      ∀ w, some w ∈ rs → squared B t z ≤ squared B t w := by
  have mem (z : Coeff n) : z ∈ rs.filterMap id ↔ some z ∈ rs := by
    simp [List.mem_filterMap]
  unfold choose
  cases eq : rs.filterMap id with
  | nil =>
    refine .inl ⟨rfl, ?_⟩
    rintro (_ | z) hz
    · rfl
    · have bad := (mem z).mpr hz
      rw [eq] at bad
      contradiction
  | cons a zs =>
    simp only [eq] at mem
    exact .inr ⟨best B t a zs, Tiny.pick_cons ..,
      (mem _).mp (List.mem_of_getElem? (best_spec B t a zs).1),
      fun w hw => best_le B t a zs w ((mem w).mpr hw)⟩

/-- A nearest reply survives the scan, even when another coefficient ties it. -/
theorem choose_nearest_iff :
    choose B t rs ∈ Truncate.answered {z | Nearest B t z} ↔
      ∃ z, some z ∈ rs ∧ Nearest B t z := by
  rcases choose_spec B t rs with ⟨eq, all⟩ | ⟨z, eq, hz, le⟩
  · rw [eq]
    exact ⟨fun h => (Truncate.none_not_answered _ h).elim, fun ⟨_, hr, _⟩ => by
      cases all _ hr⟩
  · rw [eq, Truncate.some_answered]
    exact ⟨fun h => ⟨z, hz, h⟩, fun ⟨w, hw, near⟩ u => (le w hw).trans (near u)⟩

end Selection

section Gate

variable (c : Schedule) (B : Basis m n) (t t₁ t₂ : Fin m → ℚ) (h : Coeff n)
    (xs ys : List (Coeff n)) (draw : Interpreter n M) (φ : Draw k n)

/-- The short-circuit test implements a non-strict cap on the full charge,
including when the initial pair check fails. -/
theorem gate_charge :
    hashGate c B t t₁ t₂ h xs ys φ = true ↔ charge c B t t₁ t₂ h xs ys φ ≤ Meter.limit c n := by
  rw [hashGate, gate_eq, Meter.accept_iff]
  rfl

theorem onDrawWith_keep (ok : charge c B t t₁ t₂ h xs ys φ ≤ Meter.limit c n) :
    onDrawWith c B t t₁ t₂ h xs ys draw φ =
      choose B t <$> visitWith B t t₁ t₂ h (hashPairs φ xs) ys draw :=
  ite_eq_left ((gate_charge ..).mpr ok)

theorem onDrawWith_timeout (excess : Meter.limit c n < charge c B t t₁ t₂ h xs ys φ) :
    onDrawWith c B t t₁ t₂ h xs ys draw φ = pure none :=
  ite_eq_right (mt (gate_charge ..).mp (not_le.mpr excess))

end Gate

#print axioms Interpreter
#print axioms choose
#print axioms visitWith
#print axioms charge
#print axioms onDrawWith
#print axioms runWith
#print axioms choose_spec
#print axioms choose_nearest_iff
#print axioms gate_charge
#print axioms onDrawWith_keep
#print axioms onDrawWith_timeout

end CVPRelease.DenseCoeff
