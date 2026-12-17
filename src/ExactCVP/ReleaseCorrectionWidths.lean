import ExactCVP.ReleaseCorrectionCaller

/-!
# Explicit bounds in the original parameters

N counts the leading zero. Only the scan factor and the physical arrays
are linear in N. Instruction prices use bit lengths of cursors.
-/

namespace CVPRelease.Correction

open CVPBase.Distance (denominator denominator_size)
open CVPBase.Distance.Rows (Layout)
open CVP.ResidentPack (numeratorWidth coeffWidth)
open LinftySVP.Algorithm (bits Memory)

variable {m n N base cp up cap e g v A : ℕ} {l : Layout}
    {B : Matrix (Fin m) (Fin n) ℚ} {t : Fin m → ℚ} {c : Fin n → ℤ}
    {us : List (Fin n → ℤ)} {u : Memory}

/-- Width of each original numerator and denominator. -/
def Words (B : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ) (g : ℕ) : Prop :=
  (∀ i j, (B i j).num.natAbs.size ≤ g ∧ (B i j).den.size ≤ g) ∧
  ∀ i, (t i).num.natAbs.size ≤ g ∧ (t i).den.size ≤ g

theorem wire_words (B : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ) :
    Words B t (Spec.cvpBits B t).length := by
  have small (x : ℤ) (hx : x ∈ Input.fields B t) :
      bits x ≤ (Spec.cvpBits B t).length := Input.field_width hx
  have pair (q : ℚ) (hq : q ∈ Spec.rows B ∨ q ∈ List.ofFn t) :
      q.num.natAbs.size ≤ (Spec.cvpBits B t).length ∧ q.den.size ≤ (Spec.cvpBits B t).length := by
    have mem (x : ℤ) (hx : x ∈ [q.num, ↑q.den]) : x ∈ Input.fields B t := by
      rcases hq with h | h
      · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, h, hx⟩))
      · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, h, hx⟩)
    exact ⟨small _ (mem _ (by simp)), small (q.den : ℤ) (mem _ (by simp))⟩
  refine ⟨fun i j => pair _ (.inl ?_), fun i => pair _ (.inr (List.mem_ofFn.mpr ⟨i, rfl⟩))⟩
  exact List.mem_flatten.mpr ⟨List.ofFn (B i), List.mem_ofFn.mpr ⟨i, rfl⟩,
    List.mem_ofFn.mpr ⟨j, rfl⟩⟩

def clearedBits (m n g : ℕ) := g + (1 + m*(g+(1+n*g)))

theorem Words.cleared (h : Words B t g) :
    numeratorWidth B t + (denominator B t).size ≤ clearedBits m n g := by
  have num : numeratorWidth B t ≤ g := by
    refine Finset.sup_le fun i _ => max_le (h.2 i).1 ?_
    exact Finset.sup_le fun j _ => (h.1 i j).1
  have row (i : Fin m) : (∑ j, (B i j).den.size) ≤ n*g := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (g := fun _ => g)
      (fun j _ => (h.1 i j).2)
  refine Nat.add_le_add num ((denominator_size B t).trans (Nat.add_le_add_left ?_ _))
  simpa using Finset.sum_le_sum (s := Finset.univ) (g := fun _ => g+(1+n*g))
    (fun i _ => Nat.add_le_add (h.2 i).2 (Nat.add_le_add_left (row i) 1))

theorem coeff_le (hc : ∀ i, bits (c i) ≤ v)
    (hu : ∀ y ∈ us, ∀ i, bits (y i) ≤ v) : coeffWidth c us ≤ v := by
  have all (x : Fin n → ℤ) (hx : x ∈ c::0::us) (j : Fin n) : bits (x j) ≤ v := by
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | h
    · exact hc _
    · exact Nat.zero_le _
    · exact hu _ h _
  exact Finset.sup_le fun i _ => Finset.sup_le fun j _ => all _ (List.get_mem _ i) j

/-- Address width including code targets, padded matrix cursors, and
the conservative point cursor charged by the candidate generator. -/
def addressLength (e m n N : ℕ) (l : Layout) (cp up : ℕ) :=
  (max (max (e+132) (extent m n N l cp up)) (max l.stride (cp+N*n))).size

/-- A single linear expression dominating all five upstream word budgets. -/
def width (m n cap g v A : ℕ) :=
  16*(A+1) + 3*(clearedBits m n g + v + 2*cap + 2) + cap.size

def price (W : ℕ) := 16 + 3*W + (W+1)^2

/-- Exact expansion of the resident instruction budget. -/
def scans (m n N cap : ℕ) :=
  cap * (N * (12*n + m*(9*n+16) + 26) + 7*n + 45) + 7

def timeBound (m n N cap g v A : ℕ) := (scans m n N cap + 12) * price (width m n cap g v A)

theorem steps_eq (m n N cap : ℕ) :
    CVP.ResidentFuel.stepBound m n N cap = scans m n N cap := by
  unfold CVP.ResidentFuel.stepBound CVP.ResidentRound.steps CVP.ResidentMoves.steps
    CVP.ResidentGenerate.steps CVPBase.Selection.Batch.steps
    CVPBase.Selection.Batch.perCandidate CVPBase.Distance.Rows.steps
    CVP.ResidentCommit.steps scans
  ring

theorem price_le {w W : ℕ} (le : w ≤ W) : CVPBase.Distance.Row.rate w ≤ price W := by
  have := Nat.pow_le_pow_left (Nat.add_le_add_right le 1) 2
  unfold CVPBase.Distance.Row.rate price
  omega

/-- Original data widths suffice regardless of the contents of unused memory. -/
theorem rate_le (h : Ready B t c us l base cp up u)
    (words : Words B t g) (coeff : coeffWidth c us ≤ v)
    (addr : addressLength e m n (count us) l cp up ≤ A) {pc : ℕ} (place : pc ≤ e+8) :
    rate B t c us pc l base cp up cap ≤ price (width m n cap g v A) := by
  let D := max (max (e+132) (extent m n (count us) l cp up)) (max l.stride (cp+count us*n))
  have small (i : ℕ) (hi : i ≤ D) : i.size ≤ A := (Nat.size_le_size hi).trans addr
  have H := h.high
  have R := h.room
  have lo := h.low
  have dims : e+132 ≤ D ∧ cp+n ≤ D ∧ up+count us*n ≤ D ∧
      l.matrix+m*l.stride+n ≤ D ∧ l.target+m ≤ D ∧ l.stride ≤ D ∧ cp+count us*n ≤ D := by
    unfold D extent
    omega
  have den := words.cleared
  have s₁ := small (pc+120) (by omega)
  have s₂ := small (base+count us+8) (by omega)
  have s₃ := small (pc+10+15) (by omega)
  have s₄ := small n (by omega)
  have s₅ := small (count us) (by omega)
  have s₆ := small (l.coeff+count us*n) (by omega)
  have s₇ := small (cp+count us*n) (by omega)
  have s₈ := small (up+count us*n) (by omega)
  have t₁ := small (pc+10+15+12+9+14) (by omega)
  have t₂ := small (l.matrix+m*l.stride+n) (by omega)
  have t₃ := small (l.coeff+count us*n+n) (by omega)
  have t₄ := small (n+1) (by omega)
  have t₅ := small (pc+10+15+12+28) (by omega)
  have t₆ := small (l.target+m) (by omega)
  have t₇ := small l.stride (by omega)
  have t₈ := small m (by omega)
  have t₉ := small (pc+10+15+64) (by omega)
  have t₀ := small (base+count us) (by omega)
  have u₁ := small (base+count us+7) (by omega)
  have u₂ := small l.matrix (by omega)
  have u₃ := small l.target (by omega)
  have u₄ := small l.coeff (by omega)
  have u₅ := small cp (by omega)
  have u₆ := small up (by omega)
  have u₇ := small (pc+10+96+13) (by omega)
  have u₈ := small (cp+n) (by omega)
  unfold rate CVP.ResidentFuel.rateBound CVP.ResidentRound.rate CVP.ResidentMoves.rate
    CVP.ResidentSelect.fee
  refine max_le (price_le ?_) (max_le (max_le (max_le (price_le ?_) (price_le ?_))
    (price_le ?_)) (price_le ?_))
  all_goals
    simp only [CVP.ResidentFuel.width, CVP.ResidentGenerate.width,
      CVPBase.Selection.Batch.width, CVPBase.Distance.Rows.width,
      CVPBase.Distance.Row.width, CVPBase.Selection.Batch.shift,
      CVP.ResidentRound.restoreWidth, CVP.ResidentCommit.width, width]
    omega

end CVPRelease.Correction
#print axioms CVPRelease.Correction.wire_words
#print axioms CVPRelease.Correction.rate_le
