import ExactCVP.ReleaseCachePriceShared

/-!
# Public wire prices before filtering

All statements use the original rank and input length as cost indices.
The data chosen at those indices can depend on the entire replay.
-/

namespace CVPRelease.CachePrice

open CVP.Parameters (HasRate Cost)
open Spec (Basis cvpBits)
open GramCore (Data Column)
open GramScale (columns rhs)
open GramRebase (scale)
open PickScan (Fraction)
open ActualTags (queries)
open Greedy (Tapes replay)
open InputBounds (W)
open RationalChart (projectOff)

variable {b m n L F a h k r : ℕ} {B A : Basis m n} {t : Fin m → ℚ}
    {X : Data m n} {y : Column m} {D : ℤ} {q : ℚ} {p : Fraction}

/-- Prices for the representation obtained by canonical clearing. -/
def WirePrices (b F a : ℕ) (A : Basis m n) (t : Fin m → ℚ) (p : Fraction) (q : ℚ) : Prop :=
  Prices b F a (columns A t) (rhs A t) (Twice.inputDen A t) A p q

/-- A source, any projected rank on that source, and every offset in
the computed (product-scale) cache. The two suffix forms use a common
bound but do not have to agree as integer arrays. -/
structure AllRanks (b F a : ℕ) (A : Basis m n) (t : Fin m → ℚ) (p : Fraction) (q : ℚ) : Prop where
  original : WirePrices b F a A t p q
  projected : ∀ k ≤ n, WirePrices b F a (Projector.image A k) (projectOff A k t) p q
  computed : ∀ k, Prices b F a (LayerCache.columns (columns A t) (rhs A t) k)
    (LayerCache.rhs (columns A t) (rhs A t) k)
    (scale (columns A t) (rhs A t) (Twice.inputDen A t) k) (Projector.image A k) p q

theorem Public.all_ranks (src : Public L A t) (wide : publicSize L ≤ b)
    (front : F.size ≤ b) (base : a.size ≤ b) (raw : Raw b p) (q : ℚ) :
    AllRanks b F a A t p q := by
  have d := src.source.data.toSizes
  have lw := (wire_le L).trans wide
  have lp : projectedWire L ≤ b := (Nat.le_add_left ..).trans wide
  exact ⟨prices (d.mono lw) front base raw A q,
    fun k hk => prices ((src.projected k hk).data.toSizes.mono lp) front base raw _ q,
    fun k => prices ((d.project k).mono ((computed_le L).trans wide)) front base raw _ q⟩

/-- An arbitrary rank equality, for example one required by a leaf layout.
The underlying cache has the actual pivot multiplier at the cut. -/
theorem suffix_prices (h : Sizes b X y D) (front : F.size ≤ b) (base : a.size ≤ b)
    (raw : Raw b p) (A : Basis m n) (q : ℚ) (eq : n-k = r) :
    Prices (fields b) F a (CacheLeaf.suffixData X y eq) (LayerCache.rhs X y k)
      (scale X y D k) (CacheLeaf.suffixBasis A eq) p q ∧
    WindowStep.inputBits (CacheLeaf.suffixCache X y D eq) p ≤ fields (fields b) := by
  subst r
  have le := le_fields b
  exact ⟨prices (h.project k) (front.trans le) (base.trans le) (raw.mono le)
    (Projector.image A k) q,h.current raw k⟩

/-- All cache requests at an arbitrary raw pair on a replay basis.
Here q need not pass any test, nor even be a positive variance. -/
theorem replay_prices (full : LinearIndependent ℚ B.col) (t : Fin m → ℚ) (x : Tapes n)
    (k : ℕ) (wide : publicSize (cvpBits B t).length ≤ b) (front : F.size ≤ b)
    (base : a.size ≤ b) (raw : Raw b p) (q : ℚ) :
    let A := (replay B x k).basis
    Prices b F a (GramRebase.current B t x k) (rhs B t) (Twice.inputDen B t) A p q ∧
    AllRanks b F a A t p q ∧
    ∀ w, AllRanks b F a A (queries A t w).1 p q ∧ AllRanks b F a A (queries A t w).2 p q := by
  obtain ⟨direct,both⟩ := replay_inputs full t x k
  have d := (original_scale full t x k).toSizes.mono ((stage_le _).trans wide)
  exact ⟨prices d front base raw _ q,direct.all_ranks wide front base raw q,fun w =>
    ⟨(both w).1.all_ranks wide front base raw q,(both w).2.all_ranks wide front base raw q⟩⟩

/-- A uniform public bound for every raw grid occurrence, even ones later
rejected. The only size parameters in addition to the original wire are
the two binary allowances for the cursor and code. -/
theorem public_prices (full : LinearIndependent ℚ B.col) (t : Fin m → ℚ) (x : Tapes n)
    (k : ℕ) (front : F.size ≤ r) (base : a ≤ F) (h : ℕ) :
    let A := (replay B x k).basis
    let b := allowance (cvpBits B t).length r h
    h ≤ b ∧ ∀ g ∈ GridRAM.output A,
      let p := GridFilter.fraction g
      let q := GridSolve.decode g
      Seed b p q ∧
      Prices b F a (GramRebase.current B t x k) (rhs B t) (Twice.inputDen B t) A p q ∧
      AllRanks b F a A t p q ∧
      ∀ w, AllRanks b F a A (queries A t w).1 p q ∧ AllRanks b F a A (queries A t w).2 p q := by
  intro A b
  obtain ⟨wide,hf,hc⟩ := allowance_le (cvpBits B t).length r h
  have bound := front.trans hf
  refine ⟨hc,?_⟩
  intro g hg p q
  have seed := (grid_seed full t x k hg).widen ((wire_le _).trans wide)
  exact ⟨seed,replay_prices full t x k wide bound ((Nat.size_le_size base).trans bound) seed.toRaw q⟩

/-- A caller with a single bound on wire length and the two logarithmic
parameters may use this explicit polynomial in that bound. -/
def single (b : ℕ) := allowance b b b

theorem single_poly : Poly single 123 := (publicSize_poly.add Poly.input).add Poly.input

theorem allowance_mono (hl : L ≤ b) (hr : r ≤ b) (hh : h ≤ b) :
    allowance L r h ≤ single b :=
  Nat.add_le_add (Nat.add_le_add (publicSize_poly.mono hl) hr) hh

theorem public_polynomials :
    Poly (fun b => layerFee (single b)) 1107 ∧
    Poly (fun b => layerRoom (single b)) 246 ∧
    Poly (fun b => spineFee (single b)) 1968 ∧
    Poly (fun b => spineRoom (single b)) 123 :=
  ⟨layerFee_poly.comp single_poly,layerRoom_poly.comp single_poly,
    spineFee_poly.comp single_poly,spineRoom_poly.comp single_poly⟩

#print axioms Public.all_ranks
#print axioms suffix_prices
#print axioms replay_prices
#print axioms public_prices
#print axioms public_polynomials

end CVPRelease.CachePrice
