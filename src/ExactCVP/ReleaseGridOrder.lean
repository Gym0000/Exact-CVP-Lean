import ExactCVP.ReleaseGridSolve
import ExactCVP.ReleaseFirstFold

/-!
# One chronological scan after drawing the shared movement list

Zero first competes just after the direct scan. All later implicit
fallbacks are dominated, also on ties. The order of the stochastic
actions is unchanged.
-/
noncomputable section
namespace CVPRelease.GridOrder
open Spec (Basis Coeff)
open CVPBase.Distance (squared)
open CVP.Parameters (Schedule cold hot)
open FirstFold (firstMin pick combine seqP pairMerge pairPruned)
open GridSolve (positions direct heated blockSize)

variable {m n : ℕ} (A : Basis m n) (t : Fin m → ℚ)

theorem minimum (l : List (Coeff n)) :
    firstMin (squared A t) l = Tiny.pick A t l := by
  by_cases h : l = []
  · subst l; rfl
  obtain ⟨eq,i,hi,low⟩ := CleanList.choose_first A t h
  rw [eq,FirstFold.firstMin_eq_some_iff_getElem]
  obtain ⟨bound,atI⟩ := List.getElem?_eq_some_iff.mp hi
  refine ⟨i,bound,atI,fun j hj => (low j _ (List.getElem?_eq_getElem hj)).1,?_⟩
  intro j hj
  obtain ⟨le,tie⟩ := low j _ (List.getElem?_eq_getElem (hj.trans bound))
  exact le.lt_of_ne (fun he => (Nat.not_le.mpr hj) (tie he))

theorem choose_eq (l : List (Coeff n)) :
    CleanList.choose A t l = (firstMin (squared A t) l).getD (fun _ => 0) := by
  rw [minimum]; rfl

theorem merge (p q : PMF (Coeff n)) :
    Compete.merge A t p q = combine (squared A t) p q := by
  simp only [Compete.merge,PMF.monad_map_eq_map,choose_eq]
  rfl

theorem scan {ι : Type} (f : ι → PMF (Coeff n)) (xs : List ι) :
    Compete.scan A t f xs =
      FirstFold.scan (squared A t) (xs.map f) (fun _ => 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [Compete.scan,merge,ih]; rfl

theorem draws {α : Type} (p : PMF α) (k : ℕ) :
    Compete.draws p k = seqP (List.replicate k p) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Compete.draws,ih,List.replicate_succ]; rfl

theorem boost (q : PMF (Coeff n)) {b : ℕ} (hb : 0 < b) :
    Compete.boost A t q b = FirstFold.block (squared A t) (b*4) q := by
  rw [Compete.boost,draws,PMF.monad_map_eq_map]
  have h := FirstFold.map_some_block (squared A t) (Nat.mul_pos hb (by decide : 0 < 4)) q
  exact (congrArg (fun f => PMF.map f (seqP (List.replicate (b*4) q)))
    (funext (choose_eq A t))).trans
      (FirstFold.map_getD_run_eq (squared A t) (fun _ => 0) h).symm

variable (c : Schedule) (us : List (Coeff n)) (search : Warm.Search n PMF)

def directLaw := direct A t RecPlan.fair c us
def trialLaw (u v : ℚ) := Warm.trial A t u v us RecPlan.fair c search

def turns :=
  pairPruned (directLaw A t c us) (trialLaw A t c us search)
    (positions A (cold c n)) (positions A (hot c n)) (blockSize c n*4) 0

theorem shape :
    (turns A t c us search).length =
    (positions A (cold c n)).length + (1 + (positions A (cold c n)).length *
      ((positions A (hot c n)).length * (blockSize c n*4))) := by
  have each (xs ys : List ℚ) :
      (xs.flatMap (FirstFold.blockActs (trialLaw A t c us search) ys (blockSize c n*4))).length =
        xs.length * (ys.length * (blockSize c n*4)) := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have block : (FirstFold.blockActs (trialLaw A t c us search) ys (blockSize c n*4) x).length =
          ys.length * (blockSize c n*4) := by
        clear ih
        induction ys with
        | nil => simp [FirstFold.blockActs]
        | cons y ys ih =>
          unfold FirstFold.blockActs at *
          rw [List.flatMap_cons,List.length_append,List.length_replicate,ih,
            List.length_cons,Nat.succ_mul,Nat.add_comm]
      rw [List.flatMap_cons,List.length_append,block,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
  rw [turns,pairPruned,List.length_append,List.length_map,List.length_cons,each,Nat.add_comm _ 1]

theorem order :
    GridSolve.walk A t RecPlan.fair c us search =
      (seqP (turns A t c us search)).map (CleanList.choose A t) := by
  let f := directLaw A t c us
  let g := trialLaw A t c us search
  let xs := positions A (cold c n)
  let ys := positions A (hot c n)
  have pos : 0 < blockSize c n := by unfold blockSize; rw [Nat.pow_eq]; positivity
  have flat := FirstFold.pairMerge_flat_pruned (squared A t) f g xs ys (blockSize c n*4)
    0 (Nat.mul_pos pos (by decide))
  have rwFlat := FirstFold.map_getD_run_eq (squared A t) 0 flat
  rw [show CleanList.choose A t = _ from funext (choose_eq A t)]
  refine Eq.trans ?_ rwFlat
  have hotLoop (u : ℚ) :
      Compete.scan A t (heated A t RecPlan.fair c us search u) ys =
        FirstFold.innerScan (squared A t) g ys (blockSize c n*4) 0 u := by
    rw [scan]
    have replace (v : ℚ) : heated A t RecPlan.fair c us search u v =
        FirstFold.block (squared A t) (blockSize c n*4) (g u v) := boost A t _ pos
    rw [funext replace]; rfl
  rw [GridSolve.walk,merge,scan,funext hotLoop,scan]
  rfl

#print axioms minimum
#print axioms boost
#print axioms shape
#print axioms order
end CVPRelease.GridOrder
