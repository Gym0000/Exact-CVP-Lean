import ExactCVP.ReleaseRouteEvent
import ExactCVP.ReleaseMiddle

/-!
# Exact chronological layers with one packed word per route

We specialize the finite home-index theorem to the numbers actually
computed from the stored columns. At a middle transition the trigger
provides the route and only the two partner IDs supply the midpoint.
-/
namespace CVPRelease.RouteLayer
open CVP CVP.PairStream CVP.IntegerAveraging CVP.BinaryFiber
open Chronology (event Hit middlePass rootPass decode)
open RouteKey (rowRules)
open RouteWord (number route side next)

variable {d m n N u k : ℕ} (M : Maps (15*d) m)
    (order : Fin n ≃ Fin (15*d) ⊕ Fin m)

abbrev Item (N n : ℕ) := Record N (Vec n)
variable (xs : Fin u → Item N n)

def home := Middle.byHome (fun i => number M order (xs i))
def sides (i : Fin u) := side (route (xs i))
def vals (i : Fin u) := (xs i).value
def midKey (i : Fin u) :=
  let p := xs i
  (enter (rowRules M order) p.rootDigit (p.inner.headD p.rootDigit) p.inner.tail p.value).1
def rootKey (i : Fin u) := (direct (rowRules M order) (xs i)).1

def pack (p : Item N n) := (route p,p.value)
def center (a : Hit u) := midpoint (vals xs a.2.1) (vals xs a.2.2)
def update (a : Hit u) := (next N (route (xs a.1)), center xs a)

theorem mid_exact (dep : ∀ i, (xs i).inner.length = k+1) :
    (home M order xs).Exact (midKey M order xs) := by
  intro i j
  rw [home,Middle.byHome_exact,midKey,midKey]
  have hi := dep i
  have hj := dep j
  cases ei : xs i with
  | mk r ds x =>
    cases ej : xs j with
    | mk s es y =>
      rw [ei] at hi
      rw [ej] at hj
      cases ds with
      | nil => simp at hi
      | cons a ds =>
        cases es with
        | nil => simp at hj
        | cons b es =>
          simp only [List.length_cons, Nat.succ.injEq] at hi hj
          exact RouteWord.middle M order r a s b ds es (hi.trans hj.symm) x y

theorem events (dep : ∀ i, (xs i).inner.length = k+1) :
    entries (rowRules M order) (List.ofFn xs) =
      (List.finRange u).map (event (midKey M order xs) (sides xs) (vals xs)) := by
  rw [entries,List.ofFn_eq_map,List.filterMap_map]
  apply List.filterMap_eq_map_iff_forall_eq_some.mpr
  intro i _
  have hi := dep i
  simp only [Function.comp_apply,event,midKey,sides,vals]
  cases ei : xs i with
  | mk r ds x =>
    rw [ei] at hi
    cases ds with
    | nil => simp at hi
    | cons a ds =>
      have e : side (route (Record.mk r (a::ds) x)) = a.2 :=
        (RouteWord.split a (ds ++ [r])).2
      rw [e]
      rfl

theorem lifted (dep : ∀ i, (xs i).inner.length = k+1) (a : Hit u) :
    pack (forward (rowRules M order) (decode (midKey M order xs) (vals xs) a)) =
      update xs a := by
  have hi := dep a.1
  apply Prod.ext
  · change route _ = next N (route (xs a.1))
    simp only [decode,midKey]
    cases e : xs a.1 with
    | mk r ds x =>
      rw [e] at hi
      cases ds with
      | nil => simp at hi
      | cons d ds => exact (RouteWord.consume d (ds ++ [r])).symm
  · rfl

theorem middle (dep : ∀ i, (xs i).inner.length = k+1) :
    (middlePass (home M order xs) (sides xs)).out.map (update xs) =
      (layer (rowRules M order) (List.ofFn xs)).map pack := by
  rw [layer,layerPairs,events M order xs dep,
    ← Chronology.middlePass_exact (mid_exact M order xs dep) (sides xs) (vals xs),
    List.map_map,List.map_map]
  exact List.map_congr_left fun i _ => (lifted M order xs dep i).symm

theorem root_exact (dep : ∀ i, (xs i).inner.length = 0) :
    (home M order xs).Exact (rootKey M order xs) := by
  intro i j
  rw [home,Middle.byHome_exact,rootKey,rootKey]
  have zero (i : Fin u) : xs i = Record.mk (xs i).rootDigit [] (xs i).value := by
    exact congrArg (fun ds => Record.mk (xs i).rootDigit ds (xs i).value)
      (List.length_eq_zero_iff.mp (dep i))
  rw [zero i,zero j]
  exact RouteWord.root M order _ _ _ _

theorem top (dep : ∀ i, (xs i).inner.length = 0) (quota : ℕ) :
    (rootPass (home M order xs) (sides xs) quota).out.map (center xs) =
    ((run (keyed (root id)) (fun _ => empty)
      ((List.ofFn xs).map (direct (rowRules M order)))).2.take quota).map
        (emit (rowRules M order)) := by
  have events : (List.ofFn xs).map (direct (rowRules M order)) =
      (List.finRange u).map (event (rootKey M order xs) (sides xs) (vals xs)) := by
    rw [List.ofFn_eq_map,List.map_map]
    apply List.map_congr_left
    intro i _
    have e : sides xs i = (xs i).rootDigit.2 := by
      rw [sides,route,List.length_eq_zero_iff.mp (dep i)]
      exact (RouteWord.split _ []).2
    rw [event,e]
    rfl
  rw [events,← Chronology.rootPass_exact (root_exact M order xs dep) (sides xs) (vals xs) quota,
    List.map_map]
  rfl

end CVPRelease.RouteLayer
