import ExactCVP.ReleaseRouteLayer
import ExactCVP.ReleaseEmitPairs

/-! # One physical representation through every level of a routed tree -/
namespace CVPRelease.Peel
open CVP CVP.BinaryFiber CVP.IntegerAveraging CVP.PairStream
open RouteWord (route side)
open RouteLayer (Item)
open Chronology (middlePass rootPass Hit)

abbrev Row (n : ℕ) := ℕ × Vec n

variable {N u n d m k : ℕ} (M : Maps (15*d) m)
    (order : Fin n ≃ Fin (15*d) ⊕ Fin m) (ys : Fin u → Row n)

def index (j : ℕ) := Middle.byHome fun i =>
  RouteWord.merge (RouteKey.residueBits j) (ys i).1 (RouteKey.vectorKey M order j (ys i).2)

def step (N j : ℕ) : List (Row n) :=
  let hits := middlePass (index M order ys j) (fun i => side (ys i).1)
  hits.out.map fun h => (EmitPairs.route (fun i => (ys i).1) (2*N) h,
    EmitPairs.pair (fun i => (ys i).2) h)

def last (B : ℕ) : List (Vec n) :=
  let hits := rootPass (index M order ys 0) (fun i => side (ys i).1) B
  hits.out.map (EmitPairs.pair fun i => (ys i).2)

def go (N B : ℕ) : ℕ → List (Row n) → List (Vec n)
  | 0, xs => last M order xs.get B
  | j+1, xs => go N B j (step M order xs.get N (j+1))

theorem length_step (N j : ℕ) : (step M order ys N j).length ≤ u := by
  rw [step,List.length_map]
  exact (Chronology.middlePass_visits ..).2.2

theorem length_last (B : ℕ) : (last M order ys B).length ≤ B := by
  rw [last,List.length_map]
  obtain ⟨_,read,lim,_⟩ := Chronology.rootPass_visits (index M order ys 0)
    (fun i => side (ys i).1) B
  exact read.symm.trans_le lim

theorem view {α β : Type} (f : ∀ {u : ℕ}, (Fin u → α) → β) (xs : Fin u → α) :
    f (List.ofFn xs).get = f xs := by
  have aux {a b : ℕ} (eq : a = b) (x : Fin a → α) (y : Fin b → α)
      (h : ∀ i, x i = y (i.cast eq)) : f x = f y := by
    subst b
    exact congrArg f (funext h)
  exact aux (List.length_ofFn ..) _ _ (by intro i; simp; rfl)

variable (xs : Fin u → Item N n)

theorem index_eq (dep : ∀ i, (xs i).inner.length = k) :
    index M order (RouteLayer.pack ∘ xs) k = RouteLayer.home M order xs := by
  apply congrArg Middle.byHome
  funext i
  simp only [RouteWord.number,dep]
  rfl

theorem step_eq (dep : ∀ i, (xs i).inner.length = k+1) :
    step M order (RouteLayer.pack ∘ xs) N (k+1) =
      (layer (RouteKey.rowRules M order) (List.ofFn xs)).map RouteLayer.pack := by
  rw [step,index_eq M order xs dep,← RouteLayer.middle M order xs dep]
  rfl

theorem last_eq (dep : ∀ i, (xs i).inner.length = 0) (B : ℕ) :
    last M order (RouteLayer.pack ∘ xs) B =
      (outputs (RouteKey.rowRules M order) (List.ofFn xs)).take B := by
  have depth : ∀ p ∈ List.ofFn xs, p.inner.length = 0 := by
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    exact dep i
  rw [last,index_eq M order xs dep,outputs,online_eq_layers _ 0 _ depth,layers,← List.map_take]
  exact RouteLayer.top M order xs dep B

theorem chronological (B : ℕ) (k : ℕ) (zs : List (Item N n))
    (dep : ∀ p ∈ zs, p.inner.length = k) :
    go M order N B k (zs.map RouteLayer.pack) =
      (outputs (RouteKey.rowRules M order) zs).take B := by
  induction k generalizing zs with
  | zero =>
    have h := last_eq M order zs.get (fun i => dep _ (List.get_mem _ i)) B
    rw [List.ofFn_get] at h
    rw [go,← h]
    have eq : zs.map RouteLayer.pack = List.ofFn (RouteLayer.pack ∘ zs.get) := by
      rw [← List.map_ofFn,List.ofFn_get]
    rw [eq]
    exact view (fun t => last M order t B) _
  | succ k ih =>
    let rule := RouteKey.rowRules M order
    have h := step_eq M order zs.get (fun i => dep _ (List.get_mem _ i))
    rw [List.ofFn_get] at h
    have eq : zs.map RouteLayer.pack = List.ofFn (RouteLayer.pack ∘ zs.get) := by
      rw [← List.map_ofFn,List.ofFn_get]
    have sub := ih _ (layer_depth rule k zs dep)
    have congr := view (fun t => step M order t N (k+1)) (RouteLayer.pack ∘ zs.get)
    rw [go,eq,congr,h,sub,outputs,outputs,routed_layer _ k zs dep]

#print axioms step
#print axioms last
#print axioms go
#print axioms chronological
end CVPRelease.Peel
