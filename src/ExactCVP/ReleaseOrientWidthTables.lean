import ExactCVP.ReleaseOrientWidthSource
import ExactCVP.ReleaseEdgeScore
import ExactCVP.ReleaseTilePriceWidth

/-!
# Signed widths on actual blocks

One bound covers all three directed edges and the replicated suffix of
each short block. The edge width depends only on the original CVP input
and the coefficient bound. It is independent of the draw, the key and the
lengths of the lists.
-/

namespace CVPRelease.OrientWidth

open Spec Twice TileRows
open CVP.Parameters (block)
open CVP.Recombination (Draw)
open CVP.Checks.AVW.Vectors (TripleIndex)

variable {m n k l u v r N : ℕ} {t t₁ t₂ : Fin m → ℚ}
    {h : Coeff n} {xs ys : List (Coeff n)}

/-- Magnitude bits of one cleared coordinate for wire length `L`. -/
def rowWidth (L k : ℕ) : ℕ := 3 * L + k + 3

/-- A common signed edge parameter computed from two lengths alone. -/
def edgeWidth (L k : ℕ) : ℕ := 7 * L + 2 * k + 8

/-- The input header covers the bit length of the row count even when
the matrix is empty. -/
theorem accWidth_le (B : Basis m n) (t : Fin m → ℚ) (k : ℕ) :
    Edge.accWidth (rowWidth (cvpBits B t).length k) m ≤ edgeWidth (cvpBits B t).length k := by
  have := (Wire.cvpBits_dimension_sizes B t).1
  unfold Edge.accWidth rowWidth edgeWidth
  omega

/-- Each coordinate table passed to the edge computation satisfies the
row bound, including all positions retained in the other list. -/
theorem selected_row_bits (B : Basis m n) (place : Placement t t₁ t₂) (hh : Fits k h)
    (hx : ∀ a ∈ xs, Fits k a) (hy : ∀ b ∈ ys, Fits k b) (φ : Draw l n) (d : Coeff n) :
    let C := prepare B t t₁ t₂
    let ps := selectPairs (hashPairs φ xs) d
    let width := rowWidth (cvpBits B t).length k
    ∀ hu hv hw,
      let J := (C.rectangle h ps ys hu hv hw).input C h
      (∀ i, Edge.Fits width (J.x i)) ∧ (∀ j, Edge.Fits width (J.y j)) ∧
      (∀ a, Edge.Fits width (J.z a)) := by
  intro C ps width hu hv hw
  exact Tables.row_bits _ B place hh (selected_sourceBits C h φ d hx hy hu hv hw)

/-- Bounds for every entry of the three full rectangular edge families,
before indexing them by blocks. -/
theorem rectangle_edge_bits (R : Tables n u v r) (B : Basis m n)
    (place : Placement t t₁ t₂) (hh : Fits k h) (src : R.SourceBits k) :
    let C := prepare B t t₁ t₂
    let W := R.wRows C h
    let D := R.zRows C
    let V := R.vRows C h
    let width := Edge.accWidth (rowWidth (cvpBits B t).length k) m
    (∀ i j, (Split.intEdge (W i) (D j)).natAbs.size ≤ width) ∧
    (∀ j a, (Split.intEdge (D j) (V a)).natAbs.size ≤ width) ∧
    (∀ a i, (Split.intEdge (V a) (W i)).natAbs.size ≤ width) := by
  obtain ⟨mid, diff, other⟩ := R.row_bits B place hh src
  exact ⟨fun i j => Edge.score_bits (mid i) (diff j),
    fun j a => Edge.score_bits (diff j) (other a),
    fun a i => Edge.score_bits (other a) (mid i)⟩

/-- The actual signed search uses clamped indices for all three edge
families. In the last table the other-list row is the first argument. -/
theorem search_edge_bits (R : Tables n u v r) (B : Basis m n)
    (place : Placement t t₁ t₂) (hh : Fits k h) (src : R.SourceBits k)
    (hN : 0 < N) (g : Split.BlockId u v r N) :
    let E := (R.search h B t t₁ t₂ hN).weights g
    TilePrice.EdgeWidth (edgeWidth (cvpBits B t).length k) E.ab ∧
    TilePrice.EdgeWidth (edgeWidth (cvpBits B t).length k) E.bc ∧
    TilePrice.EdgeWidth (edgeWidth (cvpBits B t).length k) E.ca := by
  obtain ⟨ab, bc, ca⟩ := rectangle_edge_bits R B place hh src
  let a := Split.index R.hu g.1
  let b := Split.index R.hv g.2.1
  let c := Split.index R.hw g.2.2
  have cap := accWidth_le B t k
  exact ⟨fun i j => (ab (a i) (b j)).trans cap, fun j s => (bc (b j) (c s)).trans cap,
    fun s i => (ca (c s) (a i)).trans cap⟩

/-- The recomputed integer comparison key is the sum of the three
cyclic edges for the original indices, including the fallback indices. -/
theorem search_key_bits (R : Tables n u v r) (B : Basis m n)
    (place : Placement t t₁ t₂) (hh : Fits k h) (src : R.SourceBits k)
    (hN : 0 < N) (p : TripleIndex u v r) :
    ((R.search h B t t₁ t₂ hN).key p).natAbs.size ≤ edgeWidth (cvpBits B t).length k + 2 := by
  obtain ⟨ab, bc, ca⟩ := rectangle_edge_bits R B place hh src
  let C := prepare B t t₁ t₂
  change ((R.input C h).cost p).natAbs.size ≤ _
  rw [Split.IntInput.cost_eq, ← cyclic_score]
  refine le_trans ?_ (Nat.add_le_add_right (accWidth_le B t k) 2)
  exact LinftySVP.Algorithm.bits_add_bound _ _
    (LinftySVP.Algorithm.bits_add_bound _ _ (ab p.1 p.2.1) (bc p.2.1 p.2.2))
    (Nat.le_succ_of_le (ca p.2.2 p.1))

/-- Direct instance for every key of the bucket join. The three positive
length proofs are quantified only to form the rectangle on the branch
where the program builds it. An empty side creates no obligations. -/
theorem selected_edge_bits (B : Basis m n) (place : Placement t t₁ t₂) (hh : Fits k h)
    (hx : ∀ a ∈ xs, Fits k a) (hy : ∀ b ∈ ys, Fits k b) (φ : Draw l n) (d : Coeff n) :
    let C := prepare B t t₁ t₂
    let ps := selectPairs (hashPairs φ xs) d
    ∀ hu hv hw,
      let R := C.rectangle h ps ys hu hv hw
      let S := R.search h B t t₁ t₂ (Nat.two_pow_pos (block n))
      ∀ g, let E := S.weights g
           TilePrice.EdgeWidth (edgeWidth (cvpBits B t).length k) E.ab ∧
           TilePrice.EdgeWidth (edgeWidth (cvpBits B t).length k) E.bc ∧
           TilePrice.EdgeWidth (edgeWidth (cvpBits B t).length k) E.ca := by
  intro C ps hu hv hw R S g
  exact search_edge_bits R B place hh (selected_sourceBits C h φ d hx hy hu hv hw)
    (Nat.two_pow_pos (block n)) g

/-- Width of the encoded block used to choose the trial height. This
uses the scheduled power-of-two side with its exact binary length. -/
theorem selected_height_le (B : Basis m n) (place : Placement t t₁ t₂) (hh : Fits k h)
    (hx : ∀ a ∈ xs, Fits k a) (hy : ∀ b ∈ ys, Fits k b) (φ : Draw l n) (d : Coeff n) :
    let C := prepare B t t₁ t₂
    let ps := selectPairs (hashPairs φ xs) d
    ∀ hu hv hw,
      let R := C.rectangle h ps ys hu hv hw
      let S := R.search h B t t₁ t₂ (Nat.two_pow_pos (block n))
      ∀ g, S.bits g ≤ TilePrice.heightBound (edgeWidth (cvpBits B t).length k) (block n + 1) := by
  intro C ps hu hv hw R S g
  obtain ⟨ab, bc, ca⟩ := selected_edge_bits B place hh hx hy φ d hu hv hw g
  have bound := TilePrice.height_encode_le ab bc ca
  rw [Nat.size_pow] at bound
  exact bound

#print axioms rowWidth
#print axioms edgeWidth
#print axioms accWidth_le
#print axioms selected_row_bits
#print axioms rectangle_edge_bits
#print axioms search_edge_bits
#print axioms search_key_bits
#print axioms selected_edge_bits
#print axioms selected_height_le

end CVPRelease.OrientWidth
