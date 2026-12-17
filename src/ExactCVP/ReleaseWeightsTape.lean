import ExactCVP.ReleaseWeightsBound
import ExactCVP.ReleaseWeightsPure

/-!
# A single finite bit string

Consecutive groups of `k` coordinates give the blocks of the executable sampler.
The reindexing is a bijection of complete sample spaces, including zero-length
strings. The executable functions here use the axiom-free presentation, and
their expectations are identified with those of the supplied programs.
-/

namespace CVPRelease.Weights

open Finset

variable {N m r k b : ℕ} {A : Fin N → ℕ} {w : Fin N → ℝ} {ε : ℝ} {β : Type*}

/-- The entire source of randomness, in attempt order. -/
abbrev FlatTape (m r : ℕ) := Fin (r * Nat.clog 2 m) → Bool

/-- Read column `j` of block `i`. The index computation and bound use only
natural arithmetic, including when the number or width of blocks is zero. -/
def blocks (bits : Fin (r * k) → Bool) (i : Fin r) (j : Fin k) : Bool :=
  bits ⟨j.val + k * i.val,
    Nat.lt_of_lt_of_le
      (Nat.lt_of_lt_of_eq (Nat.add_lt_add_right j.isLt (k * i.val))
        ((Nat.add_comm k (k * i.val)).trans (Nat.mul_succ k i.val).symm))
      (Nat.le_trans (Nat.mul_le_mul_left k i.isLt) (Nat.le_of_eq (Nat.mul_comm k r)))⟩

/-- Every block assignment comes from exactly one string. -/
theorem blocks_bijective (r k : ℕ) : Function.Bijective (@blocks r k) := by
  let e : (Fin (r * k) → Bool) ≃ (Fin r → Fin k → Bool) :=
    (finProdFinEquiv.symm.arrowCongr (Equiv.refl Bool)).trans (Equiv.curry _ _ _)
  exact e.bijective

theorem mean_equiv {α γ : Type*} [Fintype α] [Fintype γ] (e : α ≃ γ) (f : γ → ℝ) :
    mean (fun x => f (e x)) = mean f := by
  rw [mean, e.sum_comp, Fintype.card_congr e, mean]

theorem mean_blocks (f : (Fin r → Fin k → Bool) → ℝ) :
    mean (fun bits : Fin (r * k) → Bool => f (blocks bits)) = mean f :=
  mean_equiv (Equiv.ofBijective _ (blocks_bijective r k)) f

/-- Factorization directly on the flat tape, for arbitrary tests of each bit. -/
theorem flat_fair_bits (g : Fin r → Fin (Nat.clog 2 m) → Bool → ℝ) :
    mean (fun bits : FlatTape m r => ∏ i, ∏ j, g i j (blocks bits i j)) =
      ∏ i, ∏ j, (g i j false + g i j true) / 2 := by
  rw [mean_blocks (fun x : Tape m r => ∏ i, ∏ j, g i j (x i j))]
  exact fair_bits g

namespace Pure

/-- Bounded categorical sampling from exactly `r * Nat.clog 2 (total A)` bits. -/
def drawBits {r : ℕ} (A : Fin N → ℕ) (fallback : Fin N) (bits : FlatTape (total A) r) :
    Fin N :=
  draw A fallback (blocks bits)

/-- Transport along the equality of totals preserves uniform averages. -/
theorem draw_mean_eq (A : Fin N → ℕ) (fallback : Fin N) (r : ℕ) (f : Fin N → ℝ) :
    mean (fun x : Tape (total A) r => f (draw A fallback x)) =
      mean (fun x : Tape (Weights.total A) r => f (Weights.draw A fallback x)) := by
  simp only [draw_eq]
  exact mean_equiv (Equiv.cast (congrArg (fun m => Tape m r) (total_eq A)))
    (fun x => f (Weights.draw A fallback x))

theorem draw_error (hmass : 1 ≤ ∑ i, w i)
    (hclose : ∀ i, |(A i : ℝ) / 2 ^ b - w i| ≤ ε) (hsmall : N * ε ≤ 1 / 2)
    (fallback : Fin N) (r : ℕ) (decode : Fin N → β) (s : Set β) :
    |prob (fun x : Tape (total A) r => decode (draw A fallback x)) s - law w decode s| ≤
      1 / 2 ^ r + 2 * N * ε := by
  rw [prob, draw_mean_eq A fallback r (fun i => hit s (decode i))]
  exact Weights.draw_error hmass hclose hsmall fallback r decode s

/-- Equality of the entire decoded law, without any positivity assumption. -/
theorem drawBits_prob_eq (A : Fin N → ℕ) (fallback : Fin N) (r : ℕ)
    (decode : Fin N → β) (s : Set β) :
    prob (fun bits : FlatTape (total A) r => decode (drawBits A fallback bits)) s =
      prob (fun x : Tape (Weights.total A) r => decode (Weights.draw A fallback x)) s := by
  unfold prob drawBits
  rw [mean_blocks (fun x : Tape (total A) r => hit s (decode (draw A fallback x)))]
  exact draw_mean_eq A fallback r (fun i => hit s (decode i))

/-- Exact mixture on a single uniform string. All exhausted strings map to
the specified fallback, even when that payload also occurs on success. -/
theorem drawBits_law (hA : 0 < total A) (fallback : Fin N)
    (r : ℕ) (decode : Fin N → β) (s : Set β) :
    prob (fun bits : FlatTape (total A) r => decode (drawBits A fallback bits)) s =
      (1 - reject (total A) ^ r) * law (fun i => A i) decode s +
        reject (total A) ^ r * hit s (decode fallback) := by
  rw [drawBits_prob_eq, total_eq A]
  exact Weights.draw_law (by rwa [← total_eq A]) fallback r decode s

/-- Count whole strings and sum the weights of all indices in the preimage.
The second summand counts the fallback only when its payload lies in the event. -/
theorem drawBits_count_law (hA : 0 < total A) (fallback : Fin N) (r : ℕ)
    (decode : Fin N → β) (s : Set β) [DecidablePred (· ∈ s)] :
    (#{bits : FlatTape (total A) r | decode (drawBits A fallback bits) ∈ s} : ℝ) /
        2 ^ (r * Nat.clog 2 (total A)) =
      (1 - reject (total A) ^ r) * ((∑ i with decode i ∈ s, A i : ℕ) : ℝ) / total A +
        (if decode fallback ∈ s then reject (total A) ^ r else 0) := by
  have h := drawBits_law hA fallback r decode s
  rw [prob_eq_card, law_eq_sum, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
  have hsum : (total A : ℝ) = ∑ i, (A i : ℝ) := by rw [total_eq, total_cast]
  have hf : reject (total A) ^ r * hit s (decode fallback) =
      if decode fallback ∈ s then reject (total A) ^ r else 0 := by
    by_cases he : decode fallback ∈ s <;> simp [hit, he]
  rw [hf, ← hsum, ← mul_div_assoc] at h
  push_cast at h ⊢
  exact h

/-- Uniform flat bits give the same error guarantee for every decoded event. -/
theorem drawBits_error (hmass : 1 ≤ ∑ i, w i)
    (hclose : ∀ i, |(A i : ℝ) / 2 ^ b - w i| ≤ ε) (hsmall : N * ε ≤ 1 / 2)
    (fallback : Fin N) (r : ℕ) (decode : Fin N → β) (s : Set β) :
    |prob (fun bits : FlatTape (total A) r => decode (drawBits A fallback bits)) s -
      law w decode s| ≤ 1 / 2 ^ r + 2 * N * ε := by
  rw [drawBits_prob_eq]
  exact Weights.draw_error hmass hclose hsmall fallback r decode s

end Pure

end CVPRelease.Weights
