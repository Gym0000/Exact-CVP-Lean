module

public import CVP.DisjointSupport
public import CVP.StreamOccurrence
public import CVP.FirstTouch

/-!
# Root key safety and provenance of individual emitted pairs

This is a property of the routed execution, including every inspected
slot of a truncated run. It does not assume valid input parities.
-/

public section
namespace CVP.FixedTree
open PairStream PairMoments

variable {α κ ι : Type*} [DecidableEq κ] [DecidableEq ι] {m : ℕ}
    (R : Rules α κ) (fine : α → ι)

def coherent (z : RootEvent m α κ) : Prop :=
  z.1.2 = R.key 0 (Sum.elim id id z.2)

theorem climb_key (r : Digit m) (ds : List (Digit m)) (x : α) (s : Middle m α κ)
    (z : RootEvent m α κ) (h : (climb R r ds x s).2 = some z) :
    coherent R z := by
  induction ds generalizing x s with
  | nil =>
    simp only [climb,Option.some.injEq] at h
    subst z
    cases r.2 <;> simp [coherent,onSide]
  | cons d ds ih =>
    rw [climb] at h
    split at h
    · contradiction
    · exact ih _ _ h

theorem arrival_key (xs : List (Record m α)) (z : RootEvent m α κ)
    (hz : z ∈ (run (rise R) initial.slots xs).2) : coherent R z := by
  have step (s : Middle m α κ) (x : Record m α) (_ : True) :
      True ∧ ∀ z ∈ (rise R s x).2, coherent R z := by
    refine ⟨trivial,fun z hm => ?_⟩
    exact climb_key R x.rootDigit x.inner x.value s z (by simpa [rise] using hm)
  exact (StreamRunner.run_safe (rise R) (fun _ => True) (coherent R)
    step initial.slots xs trivial).2 z hz

theorem bin_key (xs : List (Record m α)) (k : RootKey m κ) (a b : α)
    (hp : (a,b) ∈ atKey k (edges R fine xs)) :
    R.key 0 a = k.2 ∧ R.key 0 b = k.2 := by
  have hs (v : α ⊕ α)
      (hv : v ∈ atKey k (run (rise R) initial.slots xs).2) :
      R.key 0 (Sum.elim id id v) = k.2 := by
    obtain ⟨⟨k',z⟩,hz,he⟩ := List.mem_filterMap.mp hv
    dsimp only at he
    split at he
    · next eq =>
        subst k'
        obtain rfl := Option.some.inj he
        exact (arrival_key R xs _ hz).symm
    · contradiction
  obtain ⟨ha,hb⟩ := List.mem_product.mp ((bin_exact R fine xs k).mem_iff.mp hp)
  have hl := (firsts_sub fine (arrivals R xs k).left).subset ha
  have hr := (firsts_sub fine (arrivals R xs k).right).subset hb
  obtain ⟨l,h₁,h₂⟩ := List.mem_filterMap.mp hl
  obtain ⟨r,h₃,h₄⟩ := List.mem_filterMap.mp hr
  cases l <;> cases r <;> simp [Sum.getLeft?, Sum.getRight?] at h₂ h₄
  subst a
  subst b
  exact ⟨hs _ h₁,hs _ h₃⟩

/-- Membership in a particular position of the kept list pins down
an input transition and a position in its burst. -/
theorem provenance (xs : List (Record m α)) (B : ℕ)
    (l : List (Edge m α κ)) (e : Edge m α κ) (r : List (Edge m α κ))
    (eq : (limited R fine B start xs).2.2 = l ++ e :: r) :
    ∃ pre x post u v, xs = pre ++ x :: post ∧
      let p := run (FixedTree.push R fine id) start pre
      (FixedTree.push R fine id p.1 x).2 = u ++ e :: v ∧ l = p.2 ++ u := by
  have cut := (stopped R fine B xs).1
  obtain ⟨more,hmore⟩ := List.take_prefix B (edges R fine xs)
  have h : edges R fine xs = l ++ e :: (r ++ more) := by
    rw [← cut,eq,List.append_assoc,List.cons_append] at hmore
    exact hmore.symm
  obtain ⟨a,b,c,d,f,w,t,z,_⟩ :=
    StreamRunner.run_occurrence (FixedTree.push R fine id) start xs l e (r ++ more) h
  exact ⟨a,b,c,d,f,w,t,z⟩

end CVP.FixedTree

namespace CVP.IntegerTree
open PairStream IntegerAveraging

theorem every_pair_exact {m n : ℕ} (key : ℕ → Vec n → Vec n) (xs : List (Record m (Vec n)))
    (k : RootKey m (Vec n)) (a b : Vec n)
    (hp : (a,b) ∈ atKey k (FixedTree.edges (rules key) (digits 4) xs)) :
    a + b = midpoint a b + midpoint a b := by
  obtain ⟨ha,hb⟩ := FixedTree.bin_key _ _ _ _ _ _ hp
  apply midpoint_exact
  simpa only [rules,↓reduceIte] using ha.trans hb.symm

end CVP.IntegerTree
