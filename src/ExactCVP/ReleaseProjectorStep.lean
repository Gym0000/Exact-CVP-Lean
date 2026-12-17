import ExactCVP.ReleaseProjectorRepeat

/-!
# One rational projection step and its successor

The program reads only the matrix, a rational variance and the original
rank budget. The real maps appearing below are all derived from the input.
-/

namespace CVPRelease.Projector

open CVP.FixedMoves (Ambient)
open CVP.FlagBasis CVP.RankGap CVP.Parameters
open CVP.ListCard (groupOf)
open CVP.ParityMass.Discrete (rank)
open CVPBase RationalChart ShortRank
open scoped InnerProductSpace

variable {p m n : ℕ} (A : Spec.Basis p m)

/-- Run the supplied window search on the exact Gram–Schmidt data. -/
def step (sSq : ℚ) (n : ℕ) : Next.Result m := Next.step (squares A) sSq n

/-- An implementation may reuse the old array verbatim from the cut onward. -/
theorem step_image (k : ℕ) (v : ℚ) (n : ℕ) :
    step (image A k) v n = Next.step (Pick.suffixData (squares A) k) v n := by
  rw [step, squares_image]

theorem step_none_iff (sSq : ℚ) (n : ℕ) :
    (step A sSq n).variance = none ↔ (step A sSq n).cut.val = m := by
  let z := step A sSq n
  have ht : z.cut.val ≤ m := Nat.le_of_lt_succ z.cut.isLt
  exact (Pick.afterCut_none_iff (squares A) sSq n z.index z.cut.val).trans
    ⟨fun h => le_antisymm ht h, fun h => h.ge⟩

/-- Empty inputs are terminal, even when the budget and variance are zero. -/
theorem step_empty (C : Spec.Basis p 0) (sSq : ℚ) (n : ℕ) :
    (step C sSq n).cut.val = 0 ∧ (step C sSq n).variance = none :=
  Next.empty_step (squares C) sSq n

theorem rank_groupOf (hA : LinearIndependent ℚ A.col) : rank (groupOf A) = m :=
  rank_of_basis _ _ (columnMap_injective A hA) (groupOf_lattice A)

/-- The actual next call uses the returned variance. Its selected cut is
positive even if the preceding cut was zero. The rank drop compares the
two consecutive rational matrix images. -/
structure Successor (sSq : ℚ) (n i : ℕ) (a : Fin m) (v : ℚ) : Prop where
  choice : Pick.SuccessorSpec (squares A) (columnMap A) (Real.sqrt sSq) n i a v
  scale : Next.ScaleSpec (groupOf A) (columnMap A) (Real.sqrt sSq) n i a (Real.sqrt v)
  removes : 1 ≤ (step (image A a.val) v n).cut.val
  cumulative : let z := step (image A a.val) v n
               a.val + z.cut.val = Pick.k (columnMap A) (Pick.r (Real.sqrt v) n z.index)
  rank_drop : let C := image A a.val
              rank (groupOf (image C (step C v n).cut.val)) < rank (groupOf C)

private theorem successor_of_spec {sSq v : ℚ} {i : ℕ} {a : Fin m}
    (hA : LinearIndependent ℚ A.col) (hn : 0 < n)
    (H : Next.ProjectionSpec (groupOf A) (columnMap A) (Real.sqrt sSq) n i a.val)
    (hc : Pick.SuccessorSpec (squares A) (columnMap A) (Real.sqrt sSq) n i a v)
    (hs : Next.ScaleSpec (groupOf A) (columnMap A) (Real.sqrt sSq) n i a (Real.sqrt v)) :
    Successor A sSq n i a v := by
  have hr := (Pick.r_pos H.positive n i).le
  have hu := Pick.r_le_upper hn H.positive i
  have ha := H.cut_eq.trans_le (Pick.k_mono _ hr (hr.trans hu) hu)
  refine ⟨hc, hs, ?_, ?_, ?_⟩
  · rw [step_image]
    exact hc.removes
  · dsimp only
    rw [step_image]
    exact (hc.cumulative _ _ hn H.positive ha).1.symm
  · have hi := image_independent A hA a.val
    dsimp only
    rw [rank_groupOf _ (image_independent _ hi _), rank_groupOf _ hi, step_image]
    exact hc.decreases

/-- All specifications refer to the same result of `Next.step`. In the full
case the mass is one at every scale. Otherwise `next` provides strict progress,
the exact variance formula and the Gaussian estimates for the recursive call. -/
structure StepSpec (x : Fin p → ℚ) (sSq : ℚ) (n : ℕ) (z : Next.Result m) : Prop where
  input : Ready A n
  projection : Next.ProjectionSpec (groupOf A) (columnMap A) (Real.sqrt sSq) n z.index z.cut.val
  suffix : Next.SuffixSpec (groupOf A) (columnMap A) (squares A) z.cut.val
  ready : Ready (image A z.cut.val) n
  basis : columnMap (image A z.cut.val) = Pick.suffix (columnMap A) z.cut.val
  data : squares (image A z.cut.val) = Pick.suffixData (squares A) z.cut.val
  target : euclideanEmbedding (projectOff A z.cut.val x) =
    (flag (columnMap A) z.cut.val)ᗮ.starProjection (euclideanEmbedding x)
  group_eq : groupOf (image A z.cut.val) = projectedGroup (groupOf A) (flag (columnMap A) z.cut.val)
  coordinates : (suffixCoordinate A input.independent z.cut.val).v =
    ChartBasis.suffixEquiv (columnMap A) (columnMap_injective A input.independent) projection.le_cols
  stop : z.variance = none ↔ z.cut.val = m
  full : z.cut.val = m → let P := groupOf (image A z.cut.val)
                         P = ⊥ ∧ ∀ u : ℝ, FiniteMass (P : Set (Ambient p)) u ∧
                           mass (P : Set (Ambient p)) u = 1
  next : ∀ ht : z.cut.val < m, ∃ v : ℚ, z.variance = some v ∧
    Successor A sSq n z.index ⟨z.cut.val, ht⟩ v

/-- Specialize the supplied theorem with no lattice, real map, scale root,
coordinate oracle or squared-length array among the inputs. -/
theorem step_spec (x : Fin p → ℚ) (sSq : ℚ) (hA : LinearIndependent ℚ A.col)
    (hred : Reduced A) (hm : m ≤ n) (hn : 0 < n) (hs : 0 < sSq) :
    StepSpec A x sSq n (Next.step (squares A) sSq n) := by
  have h : Ready A n := ⟨hA, hred, hm⟩
  obtain ⟨hp, ht, hstop, hfull, hnext⟩ := Next.step_spec _ _ _ sSq
    (columnMap_injective A hA) (groupOf_lattice A) h.twoHKZ hm hn hs (cast_squares A)
  refine ⟨h, hp, ht, h.image _, columnMap_image A _, squares_image A _, embed_target A _ x,
    groupOf_image A _, suffixCoordinate_v A hA hp.le_cols, hstop, ?_, ?_⟩
  · intro he
    dsimp only
    rw [groupOf_image]
    exact hfull he
  · intro hlt
    obtain ⟨v, hv, hc, hscale, _⟩ := hnext hlt
    exact ⟨v, hv, successor_of_spec A hA hn hp hc hscale⟩

/-- Direct use of the geometric reduction proof on this matrix, if available. -/
theorem step_spec_of_twoHKZ (x : Fin p → ℚ) (sSq : ℚ) (hA : LinearIndependent ℚ A.col)
    (hred : TwoHKZ (groupOf A) (columnMap A)) (hm : m ≤ n) (hn : 0 < n) (hs : 0 < sSq) :
    StepSpec A x sSq n (step A sSq n) :=
  step_spec A x sSq hA ((reduced_iff_twoHKZ A hA).mpr hred) hm hn hs

variable {A} {x : Fin p → ℚ} {sSq v : ℚ} {z : Next.Result m}

theorem Ready.step (h : Ready A n) (x : Fin p → ℚ) (hn : 0 < n) (hs : 0 < sSq) :
    StepSpec A x sSq n (step A sSq n) :=
  step_spec A x sSq h.independent h.reduced h.budget hn hs

/-- The result for any actual `some` branch, without a separate cut hypothesis. -/
theorem StepSpec.successor (H : StepSpec A x sSq n z) (hv : z.variance = some v) :
    ∃ ht : z.cut.val < m, Successor A sSq n z.index ⟨z.cut.val, ht⟩ v := by
  have ht : z.cut.val < m := lt_of_le_of_ne H.projection.le_cols
    (fun he => Option.some_ne_none v (hv.symm.trans (H.stop.mpr he)))
  obtain ⟨w, hw, hs⟩ := H.next ht
  exact ⟨ht, Option.some.inj (hw.symm.trans hv) ▸ hs⟩

/-- A second application on the concrete projected matrix and target. -/
theorem StepSpec.recurse (H : StepSpec A x sSq n z) (hv : z.variance = some v) :
    let C := image A z.cut.val
    let y := projectOff A z.cut.val x
    let z' := step C v n
    0 < v ∧ 1 ≤ z'.cut.val ∧ StepSpec C y v n z' := by
  obtain ⟨ht, hc⟩ := H.successor hv
  have hn : 0 < n := (Nat.zero_le _).trans_lt (ht.trans_le H.input.budget)
  exact ⟨hc.choice.positive, hc.removes, H.ready.step _ hn hc.choice.positive⟩

#print axioms Next.step
#print axioms step
#print axioms step_image
#print axioms step_none_iff
#print axioms step_empty
#print axioms rank_groupOf
#print axioms successor_of_spec
#print axioms step_spec
#print axioms step_spec_of_twoHKZ
#print axioms Ready.step
#print axioms StepSpec.successor
#print axioms StepSpec.recurse

end CVPRelease.Projector
