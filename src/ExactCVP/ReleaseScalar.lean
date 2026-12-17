import G2.ScalarRounded
import ExactCVP.ReleaseDrawLaw
import ExactCVP.ReleaseScalarLaw
import ExactCVP.ReleaseScalarPath

/-!
# Scalar sampling from one finite fair bit tape

`program` reads ordered index/coin blocks and returns an integer. `run` also
returns the attempt count. `release` combines the exact pushforward, the
pointwise path guarantee, and the TV estimate. `continue_law` and `continue_tv`
permit arbitrary further computation on a fresh suffix of the very same tape.

The lengths count random bits and attempts. These are numerical functions,
with no assertion about machine execution costs.
-/

namespace CVPRelease.Scalar

open GDD.Sampling G2.CVPBridge

/-- Exact law, deterministic path bound and Gaussian approximation for a single
function. The numerical assumptions are only used in the final conjunct. -/
theorem release (d : ScalarDomain) {q δ : ℚ} (hq : 0 < q) (hδ : 0 < δ) :
    let B := tapeBits d q δ
    let h := scalarBudgetCoinBits δ
    let T := scalarBudgetT δ
    let μ := (Draw.uniform (Fin B → Bool)).map (program d q δ)
    μ = scalarSampler d q δ h (scalarCutoffNumerator d q h (roundedCoin h)) ∧
      (∀ x : Fin B → Bool, 0 < (run d q δ x).1 ∧ (run d q δ x).1 ≤ scalarBudgetJ T ∧
        program d q δ x ∈ scalarWindow d (scalarCeilWidth q) T) ∧
      GDD.Prob.tvDist μ (scalarIdeal d hq) ≤ (δ : ℝ) :=
  ⟨program_law d q δ, program_path d q δ, program_tv d hq hδ⟩

/-- Apply a continuation to the scalar and all the remaining bits. The suffix
begins at the reserved boundary even when the scalar stops early. -/
def continueWith {α : Type} (d : ScalarDomain) (q δ : ℚ) (n : ℕ)
    (k : ℤ → Tape n → α) (x : Tape (tapeBits d q δ + n)) : α :=
  k (program d q δ (front _ n x)) (back (tapeBits d q δ) n x)

/-- The continuation sees independent uniform bits, without an external
random input and without any restriction on its dependence on the scalar. -/
theorem continue_law {α : Type} (d : ScalarDomain) (q δ : ℚ) (n : ℕ)
    (k : ℤ → Tape n → α) :
    let h := scalarBudgetCoinBits δ
    (Draw.uniform (Tape (tapeBits d q δ + n))).map (continueWith d q δ n k) =
      (scalarSampler d q δ h (scalarCutoffNumerator d q h (roundedCoin h))).bind
        fun z => (Draw.uniform (Tape n)).map (k z) := by
  have e := map_split (program d q δ) (id : Tape n → Tape n) k
  rw [PMF.map_id, program_law] at e
  exact e

/-- Arbitrary suffix processing preserves the scalar TV budget. -/
theorem continue_tv {α : Type} (d : ScalarDomain) {q δ : ℚ} (hq : 0 < q) (hδ : 0 < δ)
    (n : ℕ) (k : ℤ → Tape n → α) :
    GDD.Prob.tvDist
      ((Draw.uniform (Tape (tapeBits d q δ + n))).map (continueWith d q δ n k))
      ((scalarIdeal d hq).bind fun z => (Draw.uniform (Tape n)).map (k z)) ≤ (δ : ℝ) := by
  rw [continue_law]
  exact (GDD.Prob.tvDist_bind_le _ _ _).trans (G2.CVPBridge.scalar_tv d hq hδ)

/-- Retain the entire suffix as a fresh tape. -/
def withTail (d : ScalarDomain) (q δ : ℚ) (n : ℕ) :
    Tape (tapeBits d q δ + n) → ℤ × Tape n :=
  continueWith d q δ n Prod.mk

theorem withTail_law (d : ScalarDomain) (q δ : ℚ) (n : ℕ) :
    let h := scalarBudgetCoinBits δ
    (Draw.fairBits (tapeBits d q δ + n)).map (withTail d q δ n) =
      (scalarSampler d q δ h (scalarCutoffNumerator d q h (roundedCoin h))).bind
        fun z => (Draw.fairBits n).map (Prod.mk z) := by
  rw [Draw.fairBits_uniform, Draw.fairBits_uniform]
  exact continue_law d q δ n Prod.mk

/-- Pack the fresh suffix as an independent tag, including the unique zero-bit tag. -/
def withTag (d : ScalarDomain) (q δ : ℚ) (n : ℕ) :
    Tape (tapeBits d q δ + n) → ℤ × Fin (Nat.pow 2 n) :=
  continueWith d q δ n (fun z t => (z, word t))

theorem withTag_law (d : ScalarDomain) (q δ : ℚ) (n : ℕ) :
    let h := scalarBudgetCoinBits δ
    (Draw.uniform (Tape (tapeBits d q δ + n))).map (withTag d q δ n) =
      (scalarSampler d q δ h (scalarCutoffNumerator d q h (roundedCoin h))).bind
        fun z => (uniformBits n).map (Prod.mk z) := by
  have e := map_split (program d q δ) (@word n) Prod.mk
  rw [program_law, word_law] at e
  exact e

theorem withTag_tv (d : ScalarDomain) {q δ : ℚ} (hq : 0 < q) (hδ : 0 < δ) (n : ℕ) :
    GDD.Prob.tvDist
      ((Draw.uniform (Tape (tapeBits d q δ + n))).map (withTag d q δ n))
      ((scalarIdeal d hq).bind fun z => (uniformBits n).map (Prod.mk z)) ≤ (δ : ℝ) := by
  rw [withTag_law]
  exact (GDD.Prob.tvDist_bind_le _ _ _).trans (G2.CVPBridge.scalar_tv d hq hδ)

end CVPRelease.Scalar
