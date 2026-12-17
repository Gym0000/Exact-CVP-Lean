module

public import CVP.MiddleSafety
public import CVP.CircleKeys

/-! # Level invariants for the actual slot dictionary and capped outputs -/

@[expose] public section
namespace CVP.FixedTree

open PairStream PairMoments

variable {α κ ι : Type*} {m : ℕ} [DecidableEq κ] (R : Rules α κ) (P : ℕ → α → Prop)

/-- A key remembers its entire remaining path. A waiting child belongs
to the next layer and has exactly the key under which it was installed. -/
def waiting (k : MidKey m κ) (x : α) : Prop :=
  P (k.2.1.length + 2) x ∧ R.key (k.2.1.length + 1) x = k.2.2.2

def atRoot (v : RootEvent m α κ) := P 1 (Sum.elim id id v.2)

variable (step : ∀ j x y, P (j+1) x → P (j+1) y →
    R.key j x = R.key j y → P j (R.combine j x y))

include step
theorem climb_preserves (r : Digit m) (ds : List (Digit m)) (x : α) (s : Middle m α κ)
    (hx : P (ds.length+1) x) (hs : Valid (waiting R P) s) :
    let z := climb R r ds x s
    Valid (waiting R P) z.1 ∧ ∀ v, z.2 = some v → atRoot P v := by
  induction ds generalizing x s with
  | nil =>
    refine ⟨hs, fun v hv => ?_⟩
    simp only [climb,Option.some.injEq] at hv
    subst v
    cases r.2 <;> exact hx
  | cons d ds ih =>
    let k : MidKey m κ := (r, ds, d.1, R.key (ds.length+1) x)
    have ha : waiting R P k (Sum.elim id id (onSide d.2 x)) := by
      simp only [onSide]
      split <;> exact ⟨hx,rfl⟩
    obtain ⟨hs',pairs⟩ := middle_valid_tagged _ _ _ _ hs ha
    let z := keyed middleStep s (k, onSide d.2 x)
    have hz : Valid (waiting R P) z.1 := hs'
    have hp : ∀ p ∈ z.2, p.1 = k ∧ waiting R P p.1 p.2.1 ∧ waiting R P p.1 p.2.2 := pairs
    rw [climb]
    cases he : z.2 with
    | nil =>
      exact ⟨hz,by simp⟩
    | cons p ps =>
      have kv := hp p (by rw [he]; exact List.mem_cons_self ..)
      rcases p with ⟨k',l,y⟩
      change k' = k ∧ _ at kv
      obtain ⟨rfl,⟨hl,hkl⟩,hy,hky⟩ := kv
      exact ih _ z.1 (step _ _ _ hl hy (hkl.trans hky.symm)) hz

theorem root_preserves (s : Middle m α κ) (xs : List (Record m α))
    (hs : Valid (waiting R P) s)
    (hx : ∀ a ∈ xs, P (a.inner.length+1) a.value) :
    ∀ z ∈ (run (rise R) s xs).2, atRoot P z := by
  induction xs generalizing s with
  | nil => simp [run]
  | cons a xs ih =>
    obtain ⟨hs',hz⟩ := climb_preserves R P step a.rootDigit a.inner a.value s
      (hx a (List.mem_cons_self ..)) hs
    intro z hm
    obtain h | h := List.mem_append.mp hm
    · exact hz z (by simpa [rise] using h)
    · exact ih _ hs' (fun b hb => hx b (List.mem_cons_of_mem _ hb)) z h

variable [DecidableEq ι]
theorem output_preserves (fine : α → ι) (xs : List (Record m α))
    (hx : ∀ a ∈ xs, P (a.inner.length+1) a.value) (B : ℕ) :
    ∀ y ∈ capped R fine B xs, P 0 y := by
  rw [capped_eq]
  intro y hy
  obtain ⟨⟨k,l,r⟩,he,rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hy)
  have h : (l,r) ∈ atKey k (edges R fine xs) :=
    List.mem_filterMap.mpr ⟨(k,l,r),he,by simp⟩
  have root := root_preserves R P step initial.slots xs (fun _ => trivial) hx
  have safe (v : α ⊕ α) (hv : v ∈ atKey k (run (rise R) initial.slots xs).2) :
      P 1 (Sum.elim id id v) := by
    obtain ⟨⟨k',u⟩,hu,eq⟩ := List.mem_filterMap.mp hv
    split at eq
    · obtain rfl := Option.some.inj eq
      exact root _ hu
    · contradiction
  have ha := List.mem_product.mp ((bin_exact R fine xs k).mem_iff.mp h)
  obtain ⟨u,hu,eu⟩ := List.mem_filterMap.mp ((firsts_sub fine _).subset ha.1)
  obtain ⟨v,hv,ev⟩ := List.mem_filterMap.mp ((firsts_sub fine _).subset ha.2)
  obtain ⟨hl,hr⟩ := bin_key R fine xs k l r h
  apply step 0 l r _ _ (hl.trans hr.symm)
  · cases u <;> simp [Sum.getLeft?] at eu
    rw [← eu]; exact safe _ hu
  · cases v <;> simp [Sum.getRight?] at ev
    rw [← ev]; exact safe _ hv

end CVP.FixedTree
