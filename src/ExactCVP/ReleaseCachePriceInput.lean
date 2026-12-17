import ExactCVP.ReleaseCachePricePolynomial

/-!
# Certificates from the public input, at every greedy prefix

There are two representations of the direct replay. The packed state
retains the original multiplier. Clearing the replay wire again gives
its own multiplier. The two shifted wires are cleared independently.
-/

namespace CVPRelease.CachePrice

open Spec (Basis cvpBits)
open GramCore (Data Column)
open GramScale (columns rhs)
open GramRebase (Represents scale stageWidth)
open Greedy (replay Tapes)
open ActualTags (queries)
open InputBounds (W)
open RationalChart (projectOff)
open LinftySVP.Algorithm (bits Memory)
open PickScan (Fraction)
open CVPBase (gsLengthSq)

variable {m n b k L : ℕ} {A B : Basis m n} {t : Fin m → ℚ} {x : Tapes n}
    {X : Data m n} {y : Column m} {D : ℤ} {p : Fraction}

/-- Numerical sizes together with the semantics needed for a machine call. -/
structure Instance (b : ℕ) (X : Data m n) (y : Column m) (D : ℤ) (A : Basis m n)
    (t : Fin m → ℚ) : Prop extends Sizes b X y D where
  rep : Represents X y D A t
  full : LinearIndependent ℚ A.col

theorem Instance.widen (h : Instance b X y D A t) (le : b ≤ L) : Instance L X y D A t :=
  ⟨h.toSizes.mono le,h.rep,h.full⟩

/-- The returned cache uses the product scale, including at the full cut. -/
theorem Instance.suffix (h : Instance b X y D A t) (hk : k ≤ n) :
    Instance (fields b) (LayerCache.columns X y k) (LayerCache.rhs X y k) (scale X y D k)
      (Projector.image A k) (projectOff A k t) := by
  obtain ⟨rep,full⟩ := LayerCache.suffix h.rep h.full hk
  exact ⟨h.toSizes.project k,rep,full⟩

/-- A bound on exactly one canonical wire and the RAM data it denotes. -/
structure Canonical (b : ℕ) (A : Basis m n) (t : Fin m → ℚ) : Prop where
  wire : (cvpBits A t).length ≤ b
  data : Instance b (columns A t) (rhs A t) (Twice.inputDen A t) A t

theorem canonical (full : LinearIndependent ℚ A.col) (ht : (cvpBits A t).length ≤ b) :
    Canonical b A t := by
  obtain ⟨hm,hn⟩ := Wire.cvpBits_dimensions_le_of_independent A t full
  exact ⟨ht,⟨⟨hm.trans ht,hn.trans ht,
    basisBits_iff.mpr ((CacheRAM.wire_small A t).widen ht),
    (CacheRAM.wire_den A t).2.trans ht⟩,GramRebase.original A t,full⟩⟩

theorem Canonical.inputBits (h : Canonical b A t) (raw : Raw b p) :
    WindowStep.inputBits (LevelReuse.prepare A t) p ≤ fields b :=
  h.data.toSizes.inputBits raw

/-- Fixed public budget if a projected rational suffix is re-encoded. -/
def projectedWire (L : ℕ) := 4 * Nat.pow (W L + 1) 3

theorem projectedWire_poly : Poly projectedWire 123 :=
  Poly.scale 4 ((public_poly.add (Poly.const 1)).pow 3)

/-- Uniform for all projected ranks, with no need to know which
offsets the spine will actually visit. -/
structure Public (L : ℕ) (A : Basis m n) (t : Fin m → ℚ) : Prop where
  source : Canonical (W L) A t
  projected : ∀ k ≤ n, Canonical (projectedWire L) (Projector.image A k) (projectOff A k t)
  computed : ∀ k ≤ n, Instance (fields (W L))
    (LayerCache.columns (columns A t) (rhs A t) k) (LayerCache.rhs (columns A t) (rhs A t) k)
    (scale (columns A t) (rhs A t) (Twice.inputDen A t) k) (Projector.image A k) (projectOff A k t)

theorem of_target (full : LinearIndependent ℚ A.col) (ht : InputBounds.Target A t L) :
    Public L A t := by
  have c := canonical full ht.length
  refine ⟨c, fun k hk => canonical (Projector.image_independent A full k) ?_,
    fun _ hk => c.data.suffix hk⟩
  obtain ⟨mat,vec⟩ := (ht.image hk).inputs
  exact Wire.cvpBits_length_le_cubic _ _ c.data.rows ((Nat.sub_le ..).trans c.data.rank)
    (fun i j => (mat i j).size) (fun i => (vec i).size)

/-- This is the direct instance actually kept by the flag and grid code.
The same assertion works after zero steps or a complete replay. -/
theorem original_scale (full : LinearIndependent ℚ B.col) (t : Fin m → ℚ) (x : Tapes n) (k : ℕ) :
    Instance (stageWidth (cvpBits B t).length) (GramRebase.current B t x k)
      (rhs B t) (Twice.inputDen B t) (replay B x k).basis t := by
  have s := InputBounds.input full t
  have le : (cvpBits B t).length ≤ stageWidth (cvpBits B t).length := Nat.le_add_left ..
  exact ⟨⟨s.rows.trans le,s.cols.trans le,basisBits_iff.mpr (GramRebase.stage_small t x full k),
    (CacheRAM.wire_den B t).2.trans le⟩,GramRebase.at_stage t x full k,
    (Greedy.replay_represents B x full k).independent⟩

/-- No support condition on the tapes, tags, or replies. -/
theorem replay_inputs (full : LinearIndependent ℚ B.col) (t : Fin m → ℚ) (x : Tapes n) (k : ℕ) :
    let A := (replay B x k).basis
    let L := (cvpBits B t).length
    Public L A t ∧ ∀ w, Public L A (queries A t w).1 ∧ Public L A (queries A t w).2 := by
  have src := InputBounds.input full t
  have tg := src.targets (src.state x k)
  have rank := (Greedy.replay_represents B x full k).independent
  exact ⟨of_target rank tg.direct,fun w =>
    ⟨of_target rank (tg.warm w).1,of_target rank (tg.warm w).2⟩⟩

/-- Allow an arbitrary rational target with supplied public projection
bounds. This form can also be applied at a frame of the physical descent. -/
theorem from_projection (hm : m ≤ W L) (hn : n ≤ W L) (full : LinearIndependent ℚ A.col)
    (proj : ProjectionBits.Bounds (W L) A t) : Canonical (projectedWire L) A t :=
  canonical full (Wire.cvpBits_length_le_cubic A t hm hn
    (fun i j => (proj.inputs.1 i j).size) (fun i => (proj.inputs.2 i).size))

/-- The raw seed carries both physical signed words and a decoding equation. -/
structure Seed (b : ℕ) (p : Fraction) (q : ℚ) : Prop extends Raw b p where
  positive : 0 < q
  value : (p.num : ℚ) / p.den = q

theorem Seed.widen {q : ℚ} (h : Seed b p q) (le : b ≤ L) : Seed L p q :=
  ⟨h.toRaw.mono le,h.positive,h.value⟩

/-- A universal bound on the actual unreduced squares, prior to the filter.
No choice of a representative of their rational value occurs here. -/
theorem grid_seed (full : LinearIndependent ℚ B.col) (t : Fin m → ℚ) (x : Tapes n) (k : ℕ)
    {g : Grid.Width} (hg : g ∈ GridRAM.output (replay B x k).basis) :
    Seed (W (cvpBits B t).length) (GridFilter.fraction g) (GridSolve.decode g) := by
  have src := InputBounds.input full t
  obtain ⟨num,den⟩ := InputBounds.square_fields src.rows src.cols (src.state x k).wire hg
  have cap : 142 * InputBounds.base (cvpBits B t).length ^ 9 ≤ W (cvpBits B t).length :=
    InputBounds.power_le_W _ (by decide) (by decide)
  refine ⟨⟨?_,?_⟩,GridFilter.positive_decode (GridFilter.grid_positive _ _ hg),
    GridFilter.fraction_val _⟩
  · rw [GridFilter.fraction, Setup.bits_nat]
    exact num.trans cap
  · rw [GridFilter.fraction, Setup.bits_nat]
    exact den.trans cap

/-- Both filtered lists retain the original words in order. -/
theorem filtered_seed (full : LinearIndependent ℚ B.col) (t : Fin m → ℚ) (x : Tapes n)
    {d : ℕ} {g : Grid.Width} (hg : g ∈ GridSwitch.listAt (SpineBudget.basis B x) d) :
    Seed (W (cvpBits B t).length) (GridFilter.fraction g) (GridSolve.decode g) ∧
      GridSolve.decode g ∈ GridSolve.positions (SpineBudget.basis B x) d := by
  obtain ⟨mem,test⟩ := List.mem_filter.mp hg
  exact ⟨grid_seed full t x n mem, List.mem_filter.mpr ⟨List.mem_map.mpr ⟨g,mem,rfl⟩,test⟩⟩

def rawAt (u : ℕ → ℤ) (a : ℕ) : Fraction := ⟨u a,u (a+1)⟩

theorem rawAt_eq {u : Memory} {a : ℕ} {g : Grid.Width} (pair : GridRAM.PairAt u a g) :
    rawAt u a = GridFilter.fraction g := by
  rw [rawAt,pair.1,pair.2]
  rfl

/-- Every physical occurrence, including equal decoded values with
different witnesses, is checked at its own address. -/
theorem bank_seed (full : LinearIndependent ℚ B.col) (t : Fin m → ℚ) (x : Tapes n)
    {u : Memory} {a d i : ℕ}
    (bank : RSA.RAM.Lib.WordsAt u a (GridRAM.pack (GridSwitch.listAt (SpineBudget.basis B x) d)))
    (hi : i < (GridSwitch.listAt (SpineBudget.basis B x) d).length) :
    let g := (GridSwitch.listAt (SpineBudget.basis B x) d)[i]
    rawAt u (a+2*i) = GridFilter.fraction g ∧
    Seed (W (cvpBits B t).length) (rawAt u (a+2*i)) (GridSolve.decode g) ∧
    GridSolve.decode g ∈ GridSolve.positions (SpineBudget.basis B x) d := by
  have eq := rawAt_eq ((GridRAM.pack_iff _).mp bank i hi)
  exact ⟨eq,by rw [eq]; exact filtered_seed full t x (List.getElem_mem hi)⟩

#print axioms canonical
#print axioms projectedWire_poly
#print axioms original_scale
#print axioms replay_inputs
#print axioms grid_seed
#print axioms bank_seed

end CVPRelease.CachePrice
