import ExactCVP.ReleaseMixedRadixBest

/-!
# The small-rank caller after a greedy change of basis

Only the new columns, target and integer coordinate map enter the search.
The same minimum is selected as in the checked request, including ties.
-/

namespace CVPRelease.MixedRadix

open Spec CVPBase CVPBase.Distance
open Tiny (Change table push leafCount Request)

variable {m n : ℕ} (A : Basis m n) (t : Fin m → ℚ) (U : Change n)

def original (u : ℕ) : Coeff n := push U (decode A t (table A) u)

def solve : Coeff n := push U (best A t (table A))

def reply : List Bool :=
  true :: CVPBase.Encoding.pack ((List.ofFn (solve A t U)).map Tiny.field)

theorem reply_eq : reply A t U = answer (solve A t U) := by
  rw [reply, Tiny.field_eq]
  rfl

/-- The checked version agrees even when the table fails validation. -/
def evaluate (q : Request m n) : Option (Coeff n) :=
  let g := table q.basis
  if Tiny.checked g then some (push q.change (best q.basis q.target g)) else none

theorem evaluate_eq (q : Request m n) : evaluate q = q.eval := by
  unfold evaluate Request.eval Request.search
  dsimp only
  split
  · change _ = (Tiny.pick q.basis q.target (Tiny.explore q.basis q.target (table q.basis) n
      (fun _ => 0)).leaves).bind (fun x => some (push q.change x))
    rw [pick_explore]
    rfl
  · rfl

def solveSame (B : Basis m n) : Option (Coeff n) :=
  if Tiny.changeOK B A then evaluate ⟨A,t,Tiny.recover B A⟩ else none

theorem solveSame_eq (B : Basis m n) : solveSame A t B = Tiny.solveSame B A t := by
  rw [solveSame, evaluate_eq]
  rfl

variable {A U} {B : Basis m n}

/-- Ordered enumeration in the original coordinates. -/
theorem candidates_eq (ha : LinearIndependent ℚ A.col) (adj : CVP.SmallRank.Adjacent A)
    (U : Change n) :
    (Request.mk A t U).candidates = (List.range (leafCount n)).map (original A t U) := by
  let q := Request.mk A t U
  rw [Request.candidates, q.search_eq ha adj]
  change (Tiny.explore A t (table A) n (fun _ => 0)).leaves.map (push U) = _
  rw [← leaves_eq, leaves, List.map_map]
  rfl

theorem eval_eq (ha : LinearIndependent ℚ A.col) (adj : CVP.SmallRank.Adjacent A)
    (U : Change n) : (Request.mk A t U).eval = some (solve A t U) := by
  rw [← evaluate_eq, evaluate]
  exact ite_eq_left ((Tiny.checked_iff A).mpr ⟨ha,adj⟩)

/-- A code for every minimizer, uniqueness of that code, and the winning code. -/
structure Solution (B A : Basis m n) (t : Fin m → ℚ) (U : Change n) : Prop where
  ordered : (Request.mk A t U).candidates = (List.range (leafCount n)).map (original A t U)
  accepted : (Request.mk A t U).eval = some (solve A t U)
  covers : ∀ z, Nearest B t z → ∃! u, u < leafCount n ∧ original A t U u = z
  nearest : Nearest B t (solve A t U)
  index : (winner A t (table A)).index < leafCount n
  selected : original A t U (winner A t (table A)).index = solve A t U
  first : ∀ u < leafCount n, Nearest B t (original A t U u) →
    (winner A t (table A)).index ≤ u

theorem transported (ha : LinearIndependent ℚ A.col) (adj : CVP.SmallRank.Adjacent A)
    (coord : A = B * U.map (Int.castRingHom ℚ)) (hu : |U.det| = 1) :
    Solution B A t U := by
  have eq := candidates_eq t ha adj U
  have accepted := eval_eq t ha adj U
  obtain ⟨_, cover, z, hz, near⟩ := (Request.mk A t U).solution ha adj coord hu
  rw [eq] at cover
  rw [accepted] at hz
  cases Option.some.inj hz
  obtain ⟨hi,hv,_,hm⟩ := first_min A t (table A)
  refine ⟨eq, accepted, ?_, near, hi, congrArg (push U) hv.symm, ?_⟩
  · intro z hn
    obtain ⟨u,hu',he⟩ := List.mem_map.mp (cover z hn)
    have lt := List.mem_range.mp hu'
    refine ⟨u, ⟨lt,he⟩, fun v h => ?_⟩
    exact descend_injective A t (table A) le_rfl _ h.1 lt
      (Tiny.push_injective hu (h.2.trans he.symm))
  · intro u h hn
    apply (hm u h).2
    apply le_antisymm (hm u h).1
    exact (Tiny.nearest_push_iff t coord hu _).mp hn _

/-- A different presentation of the same lattice can be supplied directly. -/
theorem changed (hb : LinearIndependent ℚ B.col) (same : columnLattice A = columnLattice B)
    (coord : A = B * U.map (Int.castRingHom ℚ)) (adj : CVP.SmallRank.Adjacent A) :
    Solution B A t U ∧ solveSame A t B = some (solve A t U) := by
  have hu := Tiny.change_det hb same coord
  have hs := transported t (Tiny.change_independent hb coord hu) adj coord hu
  exact ⟨hs, (solveSame_eq A t B).trans ((Tiny.solveSame_eq B A t hb same coord).trans hs.accepted)⟩

theorem greedy (hb : LinearIndependent ℚ B.col) (coord : A = B * U.map (Int.castRingHom ℚ))
    (hu : |U.det| = 1) (flag : Adjacent.ExactFlag A) (small : IsSizeReduced A) :
    Solution B A t U :=
  transported t (Tiny.change_independent hb coord hu) (Adjacent.checked A flag small) coord hu

/-- Replay the existing successful transcript and make no further query. -/
def fromTranscript (B : Basis m n) (cs : FlagStep.Changes n) : Coeff n :=
  let s := FlagStep.run B cs n
  solve s.basis t s.change

theorem transcript (hb : LinearIndependent ℚ B.col) {cs : FlagStep.Changes n}
    (hs : FlagStep.SuccessfulThrough B cs n) :
    let s := FlagStep.run B cs n
    Solution B s.basis t s.change ∧ Nearest B t (fromTranscript t B cs) := by
  obtain ⟨_,hr,hu,small,_⟩ := FlagStep.run_spec hb hs
  have sol := greedy t hb hr.coordinates hu (fun i => (FlagStep.run_minimal hs i).2) small
  exact ⟨sol, sol.nearest⟩

#print axioms original
#print axioms solve
#print axioms reply
#print axioms evaluate
#print axioms solveSame
#print axioms fromTranscript
#print axioms reply_eq
#print axioms solveSame_eq
#print axioms candidates_eq
#print axioms eval_eq
#print axioms greedy
#print axioms evaluate_eq
#print axioms transported
#print axioms changed
#print axioms transcript

end CVPRelease.MixedRadix
