import ExactCVP.ReleaseRecurrence
import ExactCVP.ReleaseFiber
import ExactCVP.ReleaseParity
import ExactCVP.ReleaseSlack

/-!
# The Gaussian intensity inside the routed averaging tree

The coefficients are analysis-only. The implementation needs neither the
offset nor the level normalizers. The first index jump is thirteen blocks.
-/
noncomputable section
namespace CVPRelease.Reference
open CVP CVP.BinaryFiber CVP.CircleKeys CVP.IntegerAveraging CVP.RankGap CVP.ParityMass
open scoped ENNReal NNReal Classical

variable {d m n k N : ℕ} {E : Type*} [NormedAddCommGroup E] {L : AddSubgroup E}
    (e : L ≃+ ((Fin (15*d) ⊕ Fin m) → ℤ)) (M : Maps (15*d) m)
    (b : L ≃+ Vec n) (order : Fin n ≃ Fin (15*d) ⊕ Fin m)
    {s ε : ℝ} (t : E) (D : ℝ) {a : ℕ → ℝ}

def amplitude (L : AddSubgroup E) (s : ℝ) (d : ℕ) (a : ℕ → ℝ) (j : ℕ) :=
  if j = 0 then ((2:ℝ)^d)^19 / mass (L:Set E) s else a j

def coeff (N : ℕ) (s : ℝ) (a : ℕ → ℝ) (j : ℕ) :=
  ((level e M j).index : ℝ) * amplitude L s d a j / N

def ref (N : ℕ) (s : ℝ) (a : ℕ → ℝ) (j : ℕ) :=
  Fiber.onLevel (level e M j) b
    (fun x => ENNReal.ofReal (coeff e M N s a j * energy D (Slack.r s j) (x-t)))

theorem child_eq (j : ℕ) :
    ref e M b t D N s a (j+1) =
      Fiber.childWeight e M b j t (Slack.r s j) D (coeff e M N s a (j+1)) := by
  simp only [ref, Fiber.childWeight, Slack.r, pow_succ' _ j, mul_assoc]

theorem root_coeff :
    coeff e M N s a 0 = ((2:ℝ)^d)^19 / mass (L:Set E) s / N := by
  simp [coeff, amplitude, level_zero]

theorem coeff_pos (hN : 0 < N) (ha : ∀ j, 1 ≤ j → 0 < a j) (j : ℕ) :
    0 < coeff e M N s a (j+1) := by
  have h := ha (j+1) (Nat.succ_pos j)
  rw [coeff, index_level, amplitude, ite_eq_right (Nat.succ_ne_zero _)]
  positivity

theorem index_step (j : ℕ) :
    ((level e M (j+1)).index:ℝ) =
    ((level e M j).index:ℝ) * ((2:ℝ)^d)^(if j = 0 then 13 else 1 : ℕ) := by
  simp only [index_level, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← pow_add]
  congr 1
  cases j with
  | zero => simp [blocks, Nat.mul_comm]
  | succ j => simp [blocks]; ring

theorem amplitude_step (hs : 0 < mass (L:Set E) s)
    (lev : Parity.Levels L s ((2:ℝ)^d) (Slack.r s) a (k+1)) {j : ℕ} (hj : j < k+1) :
    amplitude L s d a j =
      ((2:ℝ)^d)^(if j = 0 then 13 else 1 : ℕ) * mass (L:Set E) (Slack.r s j) *
      amplitude L s d a (j+1)^2 := by
  by_cases h : j = 0
  · subst j
    simp only [amplitude, ite_true, ite_eq_right (Nat.succ_ne_zero _), Slack.r, pow_zero,
      one_mul, lev.coeff_one]
    field_simp
  · simp only [amplitude, ite_eq_right h, ite_eq_right (Nat.succ_ne_zero _), pow_one]
    exact lev.coeff_next j (by omega) hj

theorem first_coeff (lev : Parity.Levels L s ((2:ℝ)^d) (Slack.r s) a (k+1)) :
    coeff e M N s a 1 = ((2:ℝ)^d)^16 / (N * mass (L:Set E) s) := by
  rw [coeff, index_step e M 0, level_zero, AddSubgroup.index_top]
  simp only [amplitude, Nat.cast_one, one_mul, ite_true, ite_eq_right (show 1 ≠ (0:ℕ) by decide),
    lev.coeff_one, ← mul_div_assoc, ← pow_add, div_div, mul_comm (mass (L:Set E) s)]

theorem coeff_step (hN : 0 < N) (hs : 0 < mass (L:Set E) s)
    (lev : Parity.Levels L s ((2:ℝ)^d) (Slack.r s) a (k+1)) {j : ℕ} (hj : j < k+1) :
    (N:ℝ) * coeff e M N s a (j+1)^2 * mass (L:Set E) (Slack.r s j) =
      coeff e M N s a j * (level e M (j+1)).index := by
  rw [coeff, coeff, amplitude_step hs lev hj, index_step]
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  field_simp


private theorem transfer_real {I X W C H V : ℝ} (hi : 0 < I) (hv : 0 ≤ V)
    (hH : 0 ≤ H) (he : H * W = C * I)
    (hs : (1-ε) * W ≤ I * X ∧ I * X ≤ (1+ε) * W) :
    (1-ε) * (C * V) ≤ H * (V * X) ∧ H * (V * X) ≤ (1+ε) * (C * V) := by
  have bridge (q : ℝ) : H * V * (q * W) = q * (C * V) * I := by
    calc
      _ = q * (H * W) * V := by ring
      _ = _ := by rw [he]; ring
  have perm : H * V * (I * X) = H * (V * X) * I := by ring
  have l := mul_le_mul_of_nonneg_left hs.1 (mul_nonneg hH hv)
  have u := mul_le_mul_of_nonneg_left hs.2 (mul_nonneg hH hv)
  rw [bridge, perm] at l u
  exact ⟨(mul_le_mul_iff_left₀ hi).mp l, (mul_le_mul_iff_left₀ hi).mp u⟩

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology L]

theorem one_level (hN : 0 < N) (hs : 0 < s) (ha : ∀ j, 1 ≤ j → 0 < a j)
    (lev : Parity.Levels L s ((2:ℝ)^d) (Slack.r s) a (k+1))
    (flat : Slack.TreeBounds L e M (k+1) s ε)
    {j : ℕ} (hj : j < k+1) (u : L) :
    let ν := ref e M b t D N s a
    let v := Recurrence.transfer (CircleTree.rules e M b order) N j (ν (j+1)) (b u)
    ENNReal.ofReal (1-ε) * ν j (b u) ≤ v ∧ v ≤ ENNReal.ofReal (1+ε) * ν j (b u) := by
  intro ν v
  have hz : 0 ≤ 1 - ε := by
    have h := flat.scaled 0 (Nat.zero_le _)
    norm_num at h
    linarith
  have hz' : 0 ≤ 1 + ε := by linarith [flat.nonneg]
  have hc := coeff_pos e M (s:=s) hN ha j
  have w := Slack.r_pos hs j
  have eq : v = (N:ℝ≥0∞) *
      (if u ∈ level e M j then ENNReal.ofReal (coeff e M N s a (j+1)^2 *
        energy D (Slack.r s j) ((u:E)-t) *
        shifted ((level e M (j+1)).map L.subtype) (Slack.r s j) (-(u:E))) else 0) := by
    unfold v Recurrence.transfer GroupMoments.scaleBy ν
    rw [child_eq, Fiber.mass_childWeight e M b order j u t _ D _ w.ne' hc.le]
  rw [eq]
  change _ * Fiber.onLevel _ _ _ _ ≤ _ ∧ _ ≤ _ * Fiber.onLevel _ _ _ _
  simp only [Fiber.onLevel, AddEquiv.symm_apply_apply]
  by_cases hu : u ∈ level e M j
  · simp only [ite_eq_left hu]
    have sh := flat.next_mass j hj (-(u:E))
    have cent : shifted L (Slack.r s j) (-(u:E)) = mass (L:Set E) (Slack.r s j) := by
      simpa only [zero_add, GaussianMass.shift_zero] using
        (GaussianMass.periodic L (Slack.r s j) 0 (L.neg_mem u.property))
    rw [cent] at sh
    have index : (0:ℝ) < (level e M (j+1)).index := by rw [index_level]; positivity
    have step := coeff_step e M hN (mass_pos (GaussianMass.finite_mass L hs)) lev hj
    have h := transfer_real index (energy_pos D (Slack.r s j) ((u:E)-t)).le
      (show (0:ℝ) ≤ (N:ℝ) * coeff e M N s a (j+1)^2 by positivity) step sh
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hz, ← ENNReal.ofReal_mul hz',
      ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
    simp only [mul_assoc] at h ⊢
    exact ⟨ENNReal.ofReal_le_ofReal h.1, ENNReal.ofReal_le_ofReal h.2⟩
  · simp [hu]

theorem local_bounds (hN : 0 < N) (hs : 0 < s) (ha : ∀ j, 1 ≤ j → 0 < a j)
    (lev : Parity.Levels L s ((2:ℝ)^d) (Slack.r s) a (k+1))
    (flat : Slack.TreeBounds L e M (k+1) s ε) :
    let ν := ref e M b t D N s a
    let rules := CircleTree.rules e M b order
    Recurrence.LocalLower rules N k ν (ENNReal.ofReal (1-ε)) ∧
    Recurrence.LocalUpper rules N k ν (ENNReal.ofReal (1+ε)) := by
  constructor
  · intro j hj z
    obtain ⟨u, rfl⟩ := b.surjective z
    exact (one_level e M b order t D hN hs ha lev flat hj u).1
  · intro j hj z
    obtain ⟨u, rfl⟩ := b.surjective z
    exact (one_level e M b order t D hN hs ha lev flat hj u).2

end CVPRelease.Reference
