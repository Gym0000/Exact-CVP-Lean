import ExactCVP.ReleaseIntegerTableCost
import ExactCVP.ReleaseIntegerTableMass

/-!
# Boundary proofs for the executable table and flat reader

At the release settings a = 2 and p = 1, three equal negative minima
and one cutoff row give a total of 192. Each of the three attempts reads
eight bits. The last row can be returned only on exhaustion.
-/

namespace CVPRelease.IntegerTable.Boundary

open Suffix (Table total lookup minimum)
open Scalar (Tape)
open scoped Real

/-- Original reduced input fields for -7/2, 1/2 and 2/3. -/
def low : ℚ := ⟨-7, 2, by decide, by decide⟩
def high : ℚ := ⟨1, 2, by decide, by decide⟩
def scale : ℚ := ⟨2, 3, by decide, by decide⟩

def scores (i : Fin 4) : ℚ := if i.val = 3 then high else low

def tab : Table 4 := build scores (by decide) scale (2+1+3)

theorem observed : minimum scores (by decide) = low := by decide

/-- The unreduced pair is 48/8. The cutoff at equality costs twelve
instructions including preparation, whereas the mode uses the active path. -/
theorem cutoff :
    exponentNum high low scale = 48 ∧ exponentDen high low scale = 8 ∧
    rowSteps 6 high low scale = 12 ∧ rowSteps 6 low low scale = 1738 ∧
    lookup tab 3 = 0 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  exact lookup_cutoff scores (by decide) scale 6 (by decide) 3 (by decide)

theorem minima (i : Fin 4) (hi : i.val ≠ 3) : lookup tab i = 64 := by
  have h : minimum scores (by decide) = scores i := by rw [observed, scores, ite_eq_right hi]
  exact lookup_min scores (by decide) scale 6 (by decide) i h

section Machine

open LinftySVP.Algorithm RSA.RAM.Lib.Compose

private theorem score_width (i : Fin 4) : ScalarBounds.ratBits (scores i) ≤ 3 := by
  unfold scores
  split <;> decide

/-- The placed row routine returns zero at equality with no restrictions
on the initial output, intermediate products or loop registers. -/
theorem cutoff_run {m : Memory} (a : RowInputs m 6 high low scale) :
    Runs (GaussRAM.window (coinWidth 3 2 + 6)) rowText m 12 rowWrites (fun z => z 20 = 0) := by
  have input : RowInputs m 6 (scores 3) (minimum scores (by decide)) scale := by
    rw [observed]
    exact a
  have h := (row_exact (by decide : 0 < 4) (by decide : 0 < scale) score_width
    (by decide : ScalarBounds.ratBits scale ≤ 2) (by decide : 0 < 6) 3 input).runs
  have he : rowSteps 6 (scores 3) (minimum scores (by decide)) scale = 12 := by
    rw [observed]
    exact cutoff.2.2.1
  rw [he] at h
  exact h.result fun z _ out => out.trans (congrArg Nat.cast cutoff.2.2.2.2)

/-- The tied minimum uses the full series path and returns all 64 tickets. -/
theorem minimum_run {m : Memory} (a : RowInputs m 6 low low scale) :
    Runs (GaussRAM.window (coinWidth 3 2 + 6)) rowText m 1738 rowWrites
      (fun z => z 20 = 64) := by
  have input : RowInputs m 6 (scores 1) (minimum scores (by decide)) scale := by
    rw [observed]
    exact a
  have h := (row_exact (by decide : 0 < 4) (by decide : 0 < scale) score_width
    (by decide : ScalarBounds.ratBits scale ≤ 2) (by decide : 0 < 6) 1 input).runs
  have he : rowSteps 6 (scores 1) (minimum scores (by decide)) scale = 1738 := by
    rw [observed]
    exact cutoff.2.2.2.1
  rw [he] at h
  exact h.result fun z _ out => out.trans (congrArg Nat.cast (minima 1 (by decide)))

end Machine

theorem table_eq : tab = (⟨#[64, 64, 64, 0], rfl⟩ : Table 4) := by
  have h (i : Fin 4) : lookup tab i = lookup (⟨#[64, 64, 64, 0], rfl⟩ : Table 4) i := by
    fin_cases i
    · exact minima _ (by decide)
    · exact minima _ (by decide)
    · exact minima _ (by decide)
    · exact cutoff.2.2.2.2
  apply Vector.ext
  intro j hj
  exact h ⟨j, hj⟩

theorem resources :
    total tab = 192 ∧ Suffix.tapeBits tab 3 = 24 ∧ Suffix.fallbackProb tab 3 = 1 / 64 := by
  have ht : total tab = 192 := by rw [table_eq]; decide
  have hw : Nat.clog 2 192 = 8 := by decide
  refine ⟨ht, ?_, ?_⟩
  · rw [Suffix.tapeBits, ht, hw]
  · rw [Suffix.fallbackProb_eq _ _ (by omega), Weights.reject, ht, hw]
    norm_num

/-- This zero-weight index has exactly the exhaustion mass. -/
theorem fallback_mass : (Suffix.actual tab 3 id 3 3).toReal = 1 / 64 := by
  have ht : 0 < total tab := by rw [resources.1]; decide
  have hz (i : Fin 4) (hi : id i = id 3) : lookup tab i = 0 := by
    change i = 3 at hi
    rw [hi]
    exact cutoff.2.2.2.2
  exact (fallback_only tab ht 3 id 3 hz).trans
    ((Suffix.fallbackProb_eq tab 3 ht).symm.trans resources.2.2)

/-- Changing one bit from 192 to 128 in the last block selects index two
instead of exhausting. Both scans can return the very same payload. -/
theorem last_block :
    drawStatus tab 3 id (r := 3) (fun j => decide (j.val < 18)) = (true, 3) ∧
    drawStatus tab 3 id (r := 3) (fun j => decide (j.val < 17)) = (false, 2) ∧
    drawStatus tab 2 id (r := 3) (fun j => decide (j.val < 18)) = (true, 2) := by
  rw [table_eq]
  decide

/-- With no attempts every index is a possible caller-selected fallback. -/
theorem no_attempts {N : ℕ} (t : Table N) (j : Fin N) (x : Suffix.Tape t 0) :
    drawStatus t j id x = (true, j) := rfl

/-- A single score at b = 0 needs no bits. One empty block still succeeds. -/
theorem singleton :
    let t := build (N := 1) (fun _ => low) (by decide) scale 0
    total t = 1 ∧ Suffix.tapeBits t 1 = 0 ∧
      drawStatus t 0 id (r := 1) (fun _ => false) = (false, 0) := by
  decide

/-- Zero reverse coordinates leave the categorical result unchanged. -/
theorem empty_reverse {N w p : ℕ} {X : Type} (t : Table N) (j : Fin N) (f : Fin N → X)
    (q : Fin 0 → ℚ) (c : X → Fin 0 → IntegerReverse.State 0 → ℚ)
    (x : Tape (bits t 0 w p)) :
    program t j f w p q c id x =
      (Suffix.draw t j f (r := p+2) (Scalar.front _ (IntegerReverse.tapeBits 0 w p) x),
        fun _ => 0) := by
  exact Prod.ext rfl (Subsingleton.elim ..)

/-- A nonzero active exponent 4/32 keeps a proper, positive subset of
the dyadic tickets. The bounds follow from the actual series error. -/
theorem active :
    let m : ℚ := ⟨-1, 2, by decide, by decide⟩
    let k := numerator 5 high m 8
    exponentNum high m 8 = 4 ∧ exponentDen high m 8 = 32 ∧ k = Series.coin 5 4 32 ∧
      0 < k ∧ k < 32 := by
  intro m k
  have hx : exponentNum high m 8 = 4 := by decide
  have hy : exponentDen high m 8 = 32 := by decide
  have hk : k = Series.coin 5 4 32 := by
    unfold k
    rw [numerator_coin (by decide : 0 < 5), hx, hy]
  refine ⟨hx, hy, hk, ?_⟩
  have he := (Series.coin_spec 5 (by decide : (0 : ℤ) ≤ 4) (by decide : (0 : ℤ) < 32)).2
  rw [← hk, abs_le] at he
  clear hk
  generalize k = n at he ⊢
  rw [neg_mul] at he
  norm_num at he
  have hl := Real.add_one_le_exp (-(π * (4 / 32)))
  have hu : Real.exp (-(π * (4 / 32))) ≤ 8 / 11 := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith only [Real.add_one_le_exp (π * (4 / 32)), Real.pi_gt_three]
  norm_num at hl hu
  have hl' : 0 < (n : ℝ) := by linarith only [hl, Real.pi_lt_four, he]
  have hu' : (n : ℝ) < 32 := by linarith only [hu, he]
  exact_mod_cast And.intro hl' hu'

private theorem split_at (n k : ℕ) (hn : n = 24) :
    let x : Tape (n+k) := fun j => decide (j.val ≠ 24)
    Scalar.front n k x = (fun _ => true) ∧ Scalar.back n k x = (fun j => decide (0 < j.val)) := by
  subst n
  constructor
  · funext j
    exact decide_eq_true (ne_of_lt j.isLt)
  · funext j
    change decide (24 + j.val ≠ 24) = _
    exact decide_eq_decide.mpr (by omega)

/-- The entire first interval rejects. Its fallback selects the center
function used by the adaptive reverse reader on the second interval. -/
theorem adaptive :
    let c := fun (y : Fin 4) (i : Fin 2) (z : IntegerReverse.State 2) =>
      if y.val = 3 then (if i = 0 ∧ z 1 = 3 then (-5/2 : ℚ) else 3) else 0
    let x : Tape (bits tab 2 1 1) := fun j => decide (j.val ≠ 24)
    programStatus tab 3 id 1 1 (fun _ => 1) c id x = (true, 3, ![-3, 3]) := by
  intro c x
  let n := Suffix.tapeBits tab 3
  let k := IntegerReverse.tapeBits 2 1 1
  obtain ⟨front, back⟩ := split_at n k resources.2.1
  have exhausted : drawStatus tab 3 id (r := 3) (Scalar.front n k x) = (true, 3) :=
    (congrArg (drawStatus tab 3 id (r := 3)) front).trans (by
      show drawStatus tab 3 id (r := 3) (fun _ => true) = (true, 3)
      rw [table_eq]
      decide)
  have h : IntegerReverse.program 1 1 (fun _ => 1) (c 3) (Scalar.back n k x) = ![-3, 3] :=
    (congrArg (IntegerReverse.program 1 1 (fun _ => 1) (c 3)) back).trans
      IntegerReverse.adaptive_boundary
  exact programStatus_of_split tab 3 id 1 1 (fun _ => 1) c id x (true, 3) ![-3, 3] exhausted h

#print axioms low
#print axioms high
#print axioms scale
#print axioms scores
#print axioms tab
#print axioms observed
#print axioms cutoff
#print axioms minima
#print axioms score_width
#print axioms cutoff_run
#print axioms minimum_run
#print axioms table_eq
#print axioms resources
#print axioms fallback_mass
#print axioms last_block
#print axioms no_attempts
#print axioms singleton
#print axioms empty_reverse
#print axioms active
#print axioms split_at
#print axioms adaptive

end CVPRelease.IntegerTable.Boundary
