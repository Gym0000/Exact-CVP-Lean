module

public import LinftySVP.Algorithm.StructuredLayout

@[expose] public section


/-!
# Finite footprints in sparse RAM memory
A partial heap distinguishes an owned zero from an absent cell. A machine memory
satisfies an assertion on a finite restriction. Registers include the real control cell.
-/

namespace LinftySVP.Layered
open Algorithm Structured.Named

abbrev Heap := ℕ → Option ℤ
abbrev HProp := Heap → Prop

def Heap.slice (d : Finset ℕ) (v : ℕ → ℤ) : Heap :=
  fun a => if a ∈ d then some (v a) else none

def holds (P : HProp) (m : Memory) : Prop := ∃ d, P (Heap.slice d m)
def emp : HProp := fun h => h = fun _ => none
def hpure (φ : Prop) : HProp := fun h => φ ∧ emp h
def pointsTo (a : ℕ) (v : ℤ) : HProp := fun h => h = Heap.slice {a} (fun _ => v)
def hexists {α : Type*} (P : α → HProp) : HProp := fun h => ∃ x, P x h
def sep (P Q : HProp) : HProp := fun h => ∃ l r, P l ∧ Q r ∧
  (∀ a, l a = none ∨ r a = none) ∧ h = fun a => (l a).or (r a)

scoped infixr:60 " ∗ " => sep
scoped infix:70 " ↦ₕ " => pointsTo
scoped notation "⌜" p "⌝" => hpure p

theorem sep_assoc (P Q R : HProp) : (P ∗ Q) ∗ R = P ∗ (Q ∗ R) := by
  have option_or_none : ∀ a b : Option ℤ, a.or b = none → a = none ∧ b = none := by
    intro a b h
    cases a <;> cases b <;> simp_all
  have option_or_assoc : ∀ a b c : Option ℤ, (a.or b).or c = a.or (b.or c) := by
    intro a b c
    cases a <;> cases b <;> cases c <;> rfl
  funext h
  apply propext
  constructor
  · rintro ⟨l, r, hl, hr, hd, he⟩
    obtain ⟨l₁, r₁, hl₁, hr₁, hd₁, he₁⟩ := hl
    subst l
    refine ⟨l₁, fun a => (r₁ a).or (r a), hl₁, ?_, ?_, ?_⟩
    · refine ⟨r₁, r, hr₁, hr, ?_, rfl⟩
      intro a
      rcases hd a with h | h
      · obtain ⟨_, h2⟩ := option_or_none _ _ h
        exact Or.inl h2
      · exact Or.inr h
    · intro a
      rcases hd a with h | h
      · obtain ⟨h1, _⟩ := option_or_none _ _ h
        exact Or.inl h1
      · rcases hd₁ a with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (by simpa [h2] using h)
    · rw [he]
      funext a
      exact option_or_assoc _ _ _
  · rintro ⟨l, r, hl, hr, hd, he⟩
    obtain ⟨r₁, r₂, hr₁, hr₂, hd₂, he₂⟩ := hr
    subst r
    refine ⟨fun a => (l a).or (r₁ a), r₂, ?_, hr₂, ?_, ?_⟩
    · refine ⟨l, r₁, hl, hr₁, ?_, rfl⟩
      intro a
      rcases hd a with h | h
      · exact Or.inl h
      · obtain ⟨h2, _⟩ := option_or_none _ _ h
        exact Or.inr h2
    · intro a
      rcases hd₂ a with h | h
      · by_cases h2 : r₂ a = none
        · exact Or.inr h2
        · rcases hd a with h1 | h1
          · exact Or.inl (by simp [h1, h])
          · exfalso
            obtain ⟨_, h3⟩ := option_or_none _ _ h1
            exact h2 h3
      · exact Or.inr h
    · rw [he]
      funext a
      exact (option_or_assoc _ _ _).symm
def cellRange (p k : ℕ) := Finset.Ico p (p + k)
def IsArray (p : ℕ) (xs : List ℤ) : HProp :=
  fun h => h = Heap.slice (cellRange p xs.length) (fun i => xs[i - p]?.getD 0)
def Junk (p k : ℕ) : HProp := fun h => ∃ v, h = Heap.slice (cellRange p k) v

/-- The holes are direct registers already owned by a separate assertion such as Pool.
The shared compiler control cell is always included and its contents are unrestricted. -/
def RegsExcept {V : Type} (a : Allocation V) (base : ℕ) (holes : Finset ℕ)
    (v : V → ℤ) : HProp := fun h =>
  (∃ w, h = Heap.slice (insert (a.limit base) (a.cells base \ holes)) w) ∧
  ∀ r, a.address base r ∉ holes → h (a.address base r) = some (v r)

def Regs {V : Type} (a : Allocation V) (base : ℕ) (v : V → ℤ) : HProp :=
  RegsExcept a base ∅ v

def bankFootprint {V : Type} (a : Allocation V) (base : ℕ) := insert (a.limit base) (a.cells base)

end LinftySVP.Layered
