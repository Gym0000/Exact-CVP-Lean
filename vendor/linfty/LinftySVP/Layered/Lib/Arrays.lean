module

public import LinftySVP.Layered.Triple

@[expose] public section


/-! Array representations and readback for concrete heap slices. -/

noncomputable section
namespace LinftySVP.Layered
open Algorithm Structured

theorem slice_sep {P Q : HProp} {d₁ d₂ : Finset ℕ} {v : ℕ → ℤ}
    (hd : Disjoint d₁ d₂) (hp : P (Heap.slice d₁ v)) (hq : Q (Heap.slice d₂ v)) :
    (P ∗ Q) (Heap.slice (d₁ ∪ d₂) v) := by
  refine ⟨_,_,hp,hq,?_,funext fun a => ?_⟩
  · intro a
    by_cases ha : a ∈ d₁
    · exact Or.inr (by simp [Heap.slice,Finset.disjoint_left.mp hd ha])
    · exact Or.inl (by simp [Heap.slice,ha])
  · by_cases ha : a ∈ d₁ <;> simp [Heap.slice,ha]

theorem Heap.slice_congr {d : Finset ℕ} {v w : ℕ → ℤ} (read : ∀ a ∈ d, v a = w a) :
    Heap.slice d v = Heap.slice d w := by
  funext a
  by_cases ha : a ∈ d <;> simp [Heap.slice,ha,read]

end LinftySVP.Layered
