import ExactCVP.ReleaseOrientWidthSource

/-!
# Supported coefficients in one dense order

A present answer passes through the optional rectangle, one of the
ordered visits and the score comparison. The split search can choose
any original triple, including its default after a list of aborts.
-/

namespace CVPRelease.OrientWidth

open Spec Twice TileRows
open CVP.Parameters (Schedule)
open CVP.Recombination (Draw)

variable {m n k l N : ℕ} {c : Schedule} {B : Basis m n} {t t₁ t₂ : Fin m → ℚ}
    {h d z : Coeff n} {xs ys : List (Coeff n)} {ps : List (Pair n)}
    {Z : LinftySVP.Algorithm.Program} {T : ℕ → ℕ} {φ : Draw l n}
    {rs : List (Option (Coeff n))}

/-- A present answer certifies that all three checks passed. Its index
is supported by the actual search, with no success condition on that search. -/
theorem pairsLaw_origin {hN : 0 < N}
    (hz : some z ∈ (pairsLaw B h t t₁ t₂ hN ps ys Z T).support) :
    let C := prepare B t t₁ t₂
    ∃ hu hv hw,
      let R := C.rectangle h ps ys hu hv hw
      ∃ p ∈ ((R.search h B t t₁ t₂ hN).law Z T).support, R.decode h p = z := by
  unfold pairsLaw runPairsWith at hz
  dsimp only at hz
  split at hz
  case isFalse => cases (PMF.mem_support_pure_iff ..).mp hz
  split at hz
  case isFalse => cases (PMF.mem_support_pure_iff ..).mp hz
  split at hz
  case isFalse => cases (PMF.mem_support_pure_iff ..).mp hz
  rename_i hu hv hw
  rw [Tables.runWith_law] at hz
  obtain ⟨r, hr, eq⟩ := (PMF.mem_support_map_iff ..).mp hz
  obtain rfl := Option.some.inj eq
  exact ⟨hu, hv, hw, (PMF.mem_support_map_iff ..).mp hr⟩

/-- Pair membership in the input square suffices, with no constraint
on order, repetitions, labels, or how the pairs were obtained. -/
theorem pairsLaw_bits {hN : 0 < N} (hh : Fits k h) (sub : ps ⊆ xs.product xs)
    (hx : ∀ a ∈ xs, Fits k a) (hy : ∀ b ∈ ys, Fits k b)
    (hz : some z ∈ (pairsLaw B h t t₁ t₂ hN ps ys Z T).support) :
    Fits (k + 2) z := by
  obtain ⟨hu, hv, hw, p, _, rfl⟩ := pairsLaw_origin hz
  have src := rectangle_sourceBits (prepare B t t₁ t₂) h sub hx hy hu hv hw
  exact Tables.decode_bits _ hh src p

/-- Every present answer for a key fits. The conclusion applies to any
key argument, since an empty selection cannot return a coefficient. -/
theorem keyLaw_bits (hh : Fits k h) (hx : ∀ a ∈ xs, Fits k a) (hy : ∀ b ∈ ys, Fits k b)
    (hz : some z ∈ (DenseCoeff.keyLaw B t t₁ t₂ h ys Z T (hashPairs φ xs) d).support) :
    Fits (k + 2) z :=
  pairsLaw_bits hh (selected_subset φ xs d) hx hy hz

/-- A reply at any position, including a missing one, is supported at
the corresponding occupied key of this same draw. -/
theorem visits_origin (hrs : rs ∈ (DenseCoeff.visits B t t₁ t₂ h xs ys Z T φ).support)
    {r : Option (Coeff n)} (hr : r ∈ rs) :
    ∃ d ∈ chosen (hashPairs φ xs),
      r ∈ (DenseCoeff.keyLaw B t t₁ t₂ h ys Z T (hashPairs φ xs) d).support := by
  have rel := (DenseCoeff.visits_support ..).mp hrs
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hr
  have hi : i.val < (chosen (hashPairs φ xs)).length := by
    rw [rel.length_eq]
    exact i.isLt
  exact ⟨_, List.get_mem _ ⟨i.val, hi⟩, rel.get hi i.isLt⟩

/-- Simultaneous width control of every present visit, before choosing
the minimum and independently of the integer gate. -/
theorem visits_bits (hh : Fits k h) (hx : ∀ a ∈ xs, Fits k a) (hy : ∀ b ∈ ys, Fits k b)
    (hrs : rs ∈ (DenseCoeff.visits B t t₁ t₂ h xs ys Z T φ).support)
    (hz : some z ∈ rs) : Fits (k + 2) z := by
  obtain ⟨_, _, hit⟩ := visits_origin hrs hz
  exact keyLaw_bits hh hx hy hit

/-- The comparison of optional replies can only return a present member.
No assumption about which member wins a tie is needed. -/
theorem choose_mem (eq : DenseCoeff.choose B t rs = some z) : some z ∈ rs := by
  rcases DenseCoeff.choose_spec B t rs with ⟨miss, _⟩ | ⟨x, hit, mem, _⟩
  · rw [miss] at eq
    contradiction
  · rw [← eq, hit]
    exact mem

/-- Single-order bound for arbitrary targets, source shift and solver.
The timeout and a retained traversal with no answer are both allowed. -/
theorem dense_bits (hh : Fits k h) (hx : ∀ a ∈ xs, Fits k a) (hy : ∀ b ∈ ys, Fits k b)
    (hz : some z ∈ (DenseCoeff.law c B t t₁ t₂ h xs ys Z T).support) :
    Fits (k + 2) z := by
  obtain ⟨_, _, _, hrs, eq⟩ := (DenseCoeff.law_some_iff z).mp hz
  exact visits_bits hh hx hy hrs (choose_mem eq)

#print axioms pairsLaw_origin
#print axioms pairsLaw_bits
#print axioms keyLaw_bits
#print axioms visits_origin
#print axioms visits_bits
#print axioms choose_mem
#print axioms dense_bits

end CVPRelease.OrientWidth
