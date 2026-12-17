import ExactCVP.ReleaseOrient
import ExactCVP.ReleaseOrientWidthSupport
import ExactCVP.ReleaseOrientWidthTables

/-!
# Width of every supported orientation answer

The sparse scan needs one extra magnitude bit. Either dense order needs
at most two, including the answer decoded after all block trials abort.
The final comparison uses the original score and its first-on-ties rule.

* `law_bits` bounds the output of the full law. `keyLaw_bits` and
  `visits_bits` apply before the two score comparisons.
* `both_orders` gives the hash key, decoder, signed edge, comparison key
  and encoded height bounds with the actual target placements.
* `selected_edge_bits` exposes the three `TilePrice.EdgeWidth` proofs
  for one block, even without a key occupancy certificate.
-/

namespace CVPRelease.OrientWidth

open Spec Twice TileRows
open CVP.Parameters (Schedule hot block)
open CVP.Recombination (Draw)

variable {m n k : ℕ} {c : Schedule} {B : Basis m n} {t : Fin m → ℚ}
    {w : Fin n → Bool} {xs ys : List (Coeff n)} {z : Coeff n}
    {Z : LinftySVP.Algorithm.Program} {T : ℕ → ℕ}

/-- The binary shift can take the sum of two maximal positive digits
to exactly the largest positive digit of width `k + 1`. -/
theorem pairSums_bits (hx : ∀ a ∈ xs, Fits k a) (hy : ∀ b ∈ ys, Fits k b)
    (hz : z ∈ Orient.pairSums (ActualTags.bitLift w) xs ys) : Fits (k + 1) z := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Orient.mem_pairSums.mp hz
  intro j
  have left := Nat.size_le.mp (hx a ha j)
  have right := Nat.size_le.mp (hy b hb j)
  have bit := ActualTags.bitLift_binary w j
  apply Nat.size_le.mpr
  rw [Pi.add_apply, Pi.add_apply, pow_succ]
  omega

/-- The total selector returns zero for the empty scan, and otherwise
returns an actual member at the first minimum position. -/
theorem clean_choose_bits (B : Basis m n) (t : Fin m → ℚ) (hx : ∀ a ∈ xs, Fits k a) :
    Fits k (CleanList.choose B t xs) := by
  by_cases empty : xs = []
  · rw [empty, CleanList.choose_nil]
    exact zero_bits
  · obtain ⟨_, atSlot, _⟩ := (CleanList.choose_first B t empty).2
    exact hx _ (List.mem_of_getElem? atSlot)

/-- The sparse estimate also works with zero input magnitude bits. -/
theorem sparse_bits (small : xs.length * ys.length * 2 ^ hot c n ≤ 2 ^ n)
    (hx : ∀ a ∈ xs, Fits k a) (hy : ∀ b ∈ ys, Fits k b)
    (hz : z ∈ (Orient.law c B t w xs ys Z T).support) : Fits (k + 1) z := by
  rw [Orient.law_sparse small, PMF.mem_support_pure_iff] at hz
  rw [hz]
  exact clean_choose_bits B t fun _ hm => pairSums_bits hx hy hm

/-- Missing replies on either side, including double failure, require
no additional bits. The strict comparison keeps the left reply on ties. -/
theorem combine_bits (B : Basis m n) (t : Fin m → ℚ) {a b : Option (Coeff n)}
    (ha : ∀ x, a = some x → Fits k x) (hb : ∀ y, b = some y → Fits k y) :
    Fits k (Orient.combine B t a b) := by
  cases a with
  | none =>
    cases b with
    | none => exact zero_bits
    | some y => exact hb y rfl
  | some x =>
    cases b with
    | none => exact ha x rfl
    | some y =>
      rw [Orient.combine_some]
      split
      · exact hb y rfl
      · exact ha x rfl

/-- Both dense orders are run. Each projection of a supported pair
belongs to the corresponding marginal, even on solver errors. -/
theorem both_dense_bits (large : 2 ^ n < xs.length * ys.length * 2 ^ hot c n)
    (hk : 1 ≤ k) (hx : ∀ a ∈ xs, Fits k a) (hy : ∀ b ∈ ys, Fits k b)
    (hz : z ∈ (Orient.law c B t w xs ys Z T).support) : Fits (k + 2) z := by
  rw [Orient.law_dense large, PMF.mem_support_map_iff] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  have left := (PMF.mem_support_map_iff Prod.fst _ _).mpr ⟨r, hr, rfl⟩
  have right := (PMF.mem_support_map_iff Prod.snd _ _).mpr ⟨r, hr, rfl⟩
  rw [Truncate.pairLaw_fst] at left
  rw [Truncate.pairLaw_snd] at right
  refine combine_bits B t ?_ ?_
  · intro x eq
    rw [eq] at left
    exact dense_bits (bitLift_bits hk w) hx hy left
  · intro y eq
    rw [eq] at right
    exact dense_bits (bitLift_bits hk w) hy hx right

/-- Uniform coefficient width for the actual law on arbitrary lists
and tapes. There is no restriction on the basis, schedule or solver. -/
theorem law_bits (hk : 1 ≤ k) (hx : ∀ x ∈ xs, Fits k x) (hy : ∀ y ∈ ys, Fits k y)
    (hz : z ∈ (Orient.law c B t w xs ys Z T).support) : Fits (k + 2) z := by
  rcases le_or_gt (xs.length * ys.length * 2 ^ hot c n) (2 ^ n) with small | large
  · exact fun i => Nat.le_succ_of_le (sparse_bits small hx hy hz i)
  · exact both_dense_bits large hk hx hy hz

/-- A further score scan may use any collection of supported answers,
including repetitions and the empty list. Tapes may vary across entries. -/
theorem choose_support_bits (hk : 1 ≤ k) (hx : ∀ x ∈ xs, Fits k x) (hy : ∀ y ∈ ys, Fits k y)
    {zs : List (Coeff n)}
    (sub : ∀ z ∈ zs, ∃ w, z ∈ (Orient.law c B t w xs ys Z T).support) :
    Fits (k + 2) (CleanList.choose B t zs) := by
  apply clean_choose_bits
  intro z hz
  obtain ⟨_, mem⟩ := sub z hz
  exact law_bits hk hx hy mem

/-- Bounds at all occupied keys of one order, for every hash draw.
Only the nonempty branch of the caller constructs a search. -/
def OrderBounds (B : Basis m n) (t t₁ t₂ : Fin m → ℚ) (h : Coeff n)
    (us vs : List (Coeff n)) (k : ℕ) : Prop :=
  let width := edgeWidth (cvpBits B t).length k
  ∀ {l : ℕ} (φ : Draw l n), ∀ d ∈ chosen (hashPairs φ us),
    Fits 1 d ∧
    let C := prepare B t t₁ t₂
    let ps := selectPairs (hashPairs φ us) d
    ∀ hu hv hw,
      let R := C.rectangle h ps vs hu hv hw
      let S := R.search h B t t₁ t₂ (Nat.two_pow_pos (block n))
      (∀ p, Fits (k + 2) (R.decode h p) ∧ (S.key p).natAbs.size ≤ width + 2) ∧
      ∀ g, let E := S.weights g
           TilePrice.EdgeWidth width E.ab ∧ TilePrice.EdgeWidth width E.bc ∧
           TilePrice.EdgeWidth width E.ca ∧
           S.bits g ≤ TilePrice.heightBound width (block n + 1)

theorem order_bounds (B : Basis m n) {t₁ t₂ : Fin m → ℚ} {h : Coeff n}
    (place : Placement t t₁ t₂) (hh : Fits k h) (hx : ∀ a ∈ xs, Fits k a)
    (hy : ∀ b ∈ ys, Fits k b) : OrderBounds B t t₁ t₂ h xs ys k := by
  unfold OrderBounds
  intro width l φ d hd
  refine ⟨chosen_bits hd, ?_⟩
  intro C ps hu hv hw R S
  have src := selected_sourceBits C h φ d hx hy hu hv hw
  refine ⟨fun p => ⟨R.decode_bits hh src p,
    search_key_bits R B place hh src (Nat.two_pow_pos (block n)) p⟩, ?_⟩
  intro g
  obtain ⟨ab, bc, ca⟩ := selected_edge_bits B place hh hx hy φ d hu hv hw g
  exact ⟨ab, bc, ca, selected_height_le B place hh hx hy φ d hu hv hw g⟩

/-- The two actual target placements share one edge width. Each order
can use its own draw dimension. Widths hold before testing the charge,
so they also apply to every traversal the gate retains. -/
theorem both_orders (B : Basis m n) (t : Fin m → ℚ) (w : Fin n → Bool)
    (hk : 1 ≤ k) (hx : ∀ x ∈ xs, Fits k x) (hy : ∀ y ∈ ys, Fits k y) :
    OrderBounds B t t 0 (ActualTags.bitLift w) xs ys k ∧
    OrderBounds B t 0 t (ActualTags.bitLift w) ys xs k :=
  ⟨order_bounds B (Placement.left t) (bitLift_bits hk w) hx hy,
    order_bounds B (Placement.right t) (bitLift_bits hk w) hy hx⟩

#print axioms pairSums_bits
#print axioms clean_choose_bits
#print axioms sparse_bits
#print axioms combine_bits
#print axioms both_dense_bits
#print axioms law_bits
#print axioms choose_support_bits
#print axioms OrderBounds
#print axioms order_bounds
#print axioms both_orders

end CVPRelease.OrientWidth
