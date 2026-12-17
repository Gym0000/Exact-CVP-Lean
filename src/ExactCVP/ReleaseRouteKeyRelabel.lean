import ExactCVP.ReleaseRouteKeyCodes

/-!
# Replacing the dictionary keys of a stream

Injection is required only on the keys of the layer being processed.
This transports the entire output list, including its order, and the
final state of every valid bucket.
-/

namespace CVPRelease.RouteKey

open CVP.PairStream

variable {κ α β σ : Type*}

/-- Change a tag without modifying an arrival or a burst item. -/
def retag (f : κ → ℕ) (p : κ × α) : ℕ × α := (f p.1, p.2)

section Transport

variable [DecidableEq κ] {S : Set κ} {f : κ → ℕ}

theorem atKey_retag (hf : Set.InjOn f S) {k : κ} (hk : k ∈ S)
    (xs : List (κ × α)) (valid : ∀ p ∈ xs, p.1 ∈ S) :
    atKey (f k) (xs.map (retag f)) = atKey k xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨hp, hs⟩ := List.forall_mem_cons.mp valid
    have test : f p.1 = f k ↔ p.1 = k := ⟨hf hp hk, congrArg f⟩
    have h := ih hs
    unfold atKey at h ⊢
    simp only [List.map_cons, List.filterMap_cons, retag, test, h]

/-- An update of the scalar dictionary and of the original dictionary keeps
them equal on every valid key, even on keys absent from this layer. -/
theorem update_retag (hf : Set.InjOn f S) {k : κ} (hk : k ∈ S)
    {s : κ → σ} {t : ℕ → σ} (same : ∀ i ∈ S, t (f i) = s i) (v : σ) :
    ∀ i ∈ S, Function.update t (f k) v (f i) = Function.update s k v i := by
  intro i hi
  by_cases h : i = k
  · subst i
    rw [Function.update_self, Function.update_self]
  · have hne : f i ≠ f k := fun he => h (hf hi hk he)
    rw [Function.update_of_ne hne, Function.update_of_ne h, same i hi]

/-- Key replacement commutes with any keyed transition, even when one
arrival causes many outputs or no output. -/
theorem run_retag (step : σ → α → σ × List β) (hf : Set.InjOn f S)
    (xs : List (κ × α)) (valid : ∀ p ∈ xs, p.1 ∈ S)
    (s : κ → σ) (t : ℕ → σ) (same : ∀ i ∈ S, t (f i) = s i) :
    (run (keyed step) t (xs.map (retag f))).2 =
      (run (keyed step) s xs).2.map (retag f) ∧
    ∀ i ∈ S, (run (keyed step) t (xs.map (retag f))).1 (f i) =
      (run (keyed step) s xs).1 i := by
  induction xs generalizing s t with
  | nil => exact ⟨rfl, same⟩
  | cons p xs ih =>
    obtain ⟨hp, hs⟩ := List.forall_mem_cons.mp valid
    have next := ih hs _ _ (update_retag hf hp same (step (s p.1) p.2).1)
    have he : t (f p.1) = s p.1 := same _ hp
    rw [List.map_cons, run, run, List.map_append]
    simp only [keyed, retag, he, List.map_map, Function.comp_def]
    exact ⟨congrArg (_ ++ ·) next.1, next.2⟩

end Transport

/-- Exhaustive version of the middle transition. Spelling out all eight
cases keeps the executable reference free of proof dependencies. -/
def middleTick : Slot α → α ⊕ α → Slot α × List (α × α)
  | .vacant, .inl x => (.waitingLeft x, [])
  | .vacant, .inr y => (.waitingRight y, [])
  | .waitingLeft x, .inl _ => (.waitingLeft x, [])
  | .waitingLeft x, .inr y => (.closed, [(x, y)])
  | .waitingRight y, .inl x => (.closed, [(x, y)])
  | .waitingRight y, .inr _ => (.waitingRight y, [])
  | .closed, .inl _ => (.closed, [])
  | .closed, .inr _ => (.closed, [])

theorem middleTick_eq : middleTick (α := α) = middleStep := by
  funext s a
  cases s <;> cases a <;> rfl

end CVPRelease.RouteKey
