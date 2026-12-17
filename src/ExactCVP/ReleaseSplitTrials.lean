import ExactCVP.ReleaseSplitWalk

/-!
# A noisy signed trial at every rectangular block

The deterministic data of a search are separate from its PMF semantics. Each
slot evaluates the imported signed experiment once. When it returns a point,
the selector uses just the original index and its recomputed integer key.
-/

namespace CVPRelease.Split

open LinftySVP.Algorithm
open CVP.Checks.AVW.Minimum CVP.Checks.AVW.Vectors
open scoped ENNReal

variable {a b c d T D : ℕ} {Z : Program} {τ : ℕ → ℕ}

/-- The deterministic part of the procedure, shared by rational and integer inputs. -/
structure Search (a b c T : ℕ) where
  pos : 0 < T
  weights : BlockId a b c T → Weights T
  lift : BlockId a b c T → Coord T → TripleIndex a b c
  key : TripleIndex a b c → ℤ
  fallback : TripleIndex a b c

def Input.search (I : Input a b c d) (D : ℕ) (hT : 0 < T) : Search a b c T :=
  ⟨hT, I.weights D, I.lift, I.key D, I.fallback⟩

namespace Search

variable (S : Search a b c T)

/-- The imported finite signed experiment, with its own computed multiplier width. -/
def plan (g : BlockId a b c T) :=
  let w := S.weights g
  Walk.signedTrial S.pos w.ab w.bc w.ca

def candidate (g : BlockId a b c T) : Option (Coord T) → Option (TripleIndex a b c) :=
  Option.map (S.lift g)

def choose : List (Option (TripleIndex a b c)) → TripleIndex a b c :=
  select S.key S.fallback

theorem choose_abort {xs : List (Option (TripleIndex a b c))}
    (abort : ∀ x ∈ xs, x = none) : S.choose xs = S.fallback :=
  select_abort _ _ abort

theorem choose_reported {xs : List (Option (TripleIndex a b c))}
    {p : TripleIndex a b c} (hp : some p ∈ xs) :
    some (S.choose xs) ∈ xs ∧ S.key (S.choose xs) ≤ S.key p :=
  ⟨select_mem _ _ hp, select_le _ _ hp⟩

noncomputable section

/-- A fresh signed call on the cyclic pair matrices. Aborts remain visible. -/
def trial (Z : Program) (τ : ℕ → ℕ) (g : BlockId a b c T) :
    PMF (Option (TripleIndex a b c)) :=
  let w := S.weights g
  (Signed.law Z τ S.pos w.ab w.bc w.ca).map (S.candidate g)

theorem trial_eval (Z : Program) (τ : ℕ → ℕ) (g : BlockId a b c T) :
    let w := S.weights g
    let h := height (encode w.ab w.bc w.ca)
    S.trial Z τ g =
      ((S.plan g).eval (Signed.oracle Z τ (padSize T h) (Signed.precision h))).map
        (S.candidate g) := rfl

/-- All trials are performed, regardless of the candidates seen so far. -/
def outcomes (Z : Program) (τ : ℕ → ℕ) : PMF (List (Option (TripleIndex a b c))) :=
  drawAll (S.trial Z τ) (schedule a b c T)

/-- The output is always a triple in the original tables. -/
def law (Z : Program) (τ : ℕ → ℕ) : PMF (TripleIndex a b c) :=
  (S.outcomes Z τ).map S.choose

theorem outcomes_slot (Z : Program) (τ : ℕ → ℕ) {i : ℕ} {g : BlockId a b c T}
    (atSlot : (schedule a b c T)[i]? = some g) :
    (S.outcomes Z τ).map (fun xs => xs[i]?) = (S.trial Z τ g).map some :=
  drawAll_slot _ atSlot

private theorem point_le_map {α β : Type} (μ : PMF α) (f : α → β) (x : α) :
    μ x ≤ μ.map f (f x) := by
  rw [← μ.toOuterMeasure_apply_singleton, ← (μ.map f).toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_map_apply]
  exact μ.toOuterMeasure.mono (Set.singleton_subset_iff.mpr rfl)

/-- Each actual signed point mass contributes to the lifted point mass.
Clamping may also send other local responses to exactly the same triple. -/
theorem trial_mass (Z : Program) (τ : ℕ → ℕ) (g : BlockId a b c T) (p : Coord T) :
    let w := S.weights g
    Signed.law Z τ S.pos w.ab w.bc w.ca (some p) ≤
      S.trial Z τ g (some (S.lift g p)) := by
  dsimp only [trial]
  have mass (μ : PMF (Option (Coord T))) :
      μ (some p) ≤ μ.map (S.candidate g) (some (S.lift g p)) :=
    point_le_map μ (S.candidate g) (some p)
  exact mass (Signed.law Z τ S.pos (S.weights g).ab (S.weights g).bc (S.weights g).ca)

theorem trial_hit (calls : Signed.Calls Z τ) (g : BlockId a b c T) :
    let w := S.weights g
    ∃ p, Walk.First w.ab w.bc w.ca p ∧
      (2 : ℝ≥0∞) / 3 ≤ S.trial Z τ g (some (S.lift g p)) := by
  intro w
  let p := decode S.pos (minimum (encode w.ab w.bc w.ca) 0)
  obtain ⟨first, mass⟩ := calls.hit S.pos w.ab w.bc w.ca
  refine ⟨p, first, le_trans ?_ (S.trial_mass Z τ g p)⟩
  rw [← ENNReal.toReal_le_toReal (by finiteness) ((Signed.law Z τ S.pos w.ab w.bc w.ca).apply_ne_top _)]
  simpa only [ENNReal.toReal_div, ENNReal.toReal_ofNat] using mass

/-- It suffices to follow one slot and any answer whose score guarantees the
event. No restriction on the other blocks or their failure modes is needed. -/
theorem one_block (Z : Program) (τ : ℕ → ℕ) (g : BlockId a b c T)
    (p : TripleIndex a b c) (event : Set (TripleIndex a b c))
    (keep : ∀ q, S.key q ≤ S.key p → q ∈ event) :
    S.trial Z τ g (some p) ≤ (S.law Z τ).toOuterMeasure event := by
  rw [law, PMF.toOuterMeasure_map_apply]
  refine (drawAll_hit (S.trial Z τ) (mem_schedule g) (some p)).trans ?_
  exact (S.outcomes Z τ).toOuterMeasure.mono fun xs hp => keep _ (S.choose_reported hp).2

end
end Search

namespace Input

variable (I : Input a b c d)

/-- For any list of replies, even one supplied adversarially, compare true
scores and return a reported candidate whenever at least one exists. -/
theorem choose_spec (fit : I.Fits D) (hT : 0 < T)
    {xs : List (Option (TripleIndex a b c))} {p : TripleIndex a b c} (hp : some p ∈ xs) :
    let out := (I.search D hT).choose xs
    some out ∈ xs ∧ I.cost out ≤ I.cost p :=
  let h := (I.search D hT).choose_reported hp
  ⟨h.1, (I.key_le_iff fit _ _).mp h.2⟩

/-- One fixed block and one fixed optimal answer. The witnesses are absent
from the algorithm. The bound is a point mass of the real noisy trial. -/
theorem fixed_hit (fit : I.Fits D) (hT : 0 < T) (calls : Signed.Calls Z τ) :
    ∃ g ∈ schedule a b c T, ∃ p, I.Optimal p ∧
      (2 : ℝ≥0∞) / 3 ≤ (I.search D hT).trial Z τ g (some p) := by
  obtain ⟨g, hg, all⟩ := I.optimal_block fit hT
  obtain ⟨p, first, hit⟩ := (I.search D hT).trial_hit calls g
  exact ⟨g, hg, I.lift g p, all p first, hit⟩

/-- No union bound over blocks. The optimal answer need not be unique. -/
theorem success (fit : I.Fits D) (hT : 0 < T) (calls : Signed.Calls Z τ) :
    (2 : ℝ≥0∞) / 3 ≤ ((I.search D hT).law Z τ).toOuterMeasure {q | I.Optimal q} := by
  obtain ⟨g, _, p, best, hit⟩ := I.fixed_hit fit hT calls
  refine hit.trans ((I.search D hT).one_block Z τ g p _ ?_)
  intro q hq r
  exact ((I.key_le_iff fit q p).mp hq).trans (best r)

theorem success_real (fit : I.Fits D) (hT : 0 < T) (calls : Signed.Calls Z τ) :
    2/3 ≤ (((I.search D hT).law Z τ).toOuterMeasure {q | I.Optimal q}).toReal := by
  have finite : ((I.search D hT).law Z τ).toOuterMeasure {q | I.Optimal q} ≠ ⊤ := by
    rw [PMF.toOuterMeasure_apply]
    exact PMF.tsum_coe_indicator_ne_top _ _
  simpa only [ENNReal.toReal_div, ENNReal.toReal_ofNat] using
    ENNReal.toReal_mono finite (I.success fit hT calls)

end Input

#print axioms Input.search
#print axioms Search.plan
#print axioms Search.candidate
#print axioms Search.choose
#print axioms Search.choose_abort
#print axioms Search.trial_eval
#print axioms Search.outcomes_slot
#print axioms Search.trial_hit
#print axioms Search.one_block
#print axioms Input.choose_spec
#print axioms Input.fixed_hit
#print axioms Input.success
#print axioms Input.success_real

end CVPRelease.Split
