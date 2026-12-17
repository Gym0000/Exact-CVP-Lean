import ExactCVP.ReleaseSplitRecords

/-!
# Integer coordinates

Use the integer rows directly. The rational table embedding is needed only
in the correctness proof. The operational keys are squared integer norms.
-/

namespace CVPRelease.Split

open CVP.Checks.AVW.Minimum CVP.Checks.AVW.Vectors

abbrev IntTable (a d : ℕ) := Fin a → Fin d → ℤ

structure IntInput (a b c d : ℕ) where
  x : IntTable a d
  y : IntTable b d
  z : IntTable c d
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c

variable {a b c d T : ℕ}

def intEdge (x y : Fin d → ℤ) : ℤ :=
  (List.ofFn fun r => x r * x r + 2 * x r * y r).foldr (· + ·) 0

theorem edge_int (x y : Fin d → ℤ) :
    edge 1 (fun r => (x r : ℚ)) (fun r => (y r : ℚ)) = intEdge x y := by
  simp [edge, intEdge, CVPBase.Distance.clear]

namespace IntInput

variable (J : IntInput a b c d)

/-- Verify by direct squared norm on the original rows. -/
def cost (p : TripleIndex a b c) : ℤ :=
  let v := fun r => J.x p.1 r + J.y p.2.1 r + J.z p.2.2 r
  (List.ofFn fun r => v r * v r).foldr (· + ·) 0

theorem cost_eq (p : TripleIndex a b c) :
    J.cost p = ∑ r, (J.x p.1 r + J.y p.2.1 r + J.z p.2.2 r)^2 := by
  unfold cost
  rw [← List.sum_eq_foldr, List.sum_ofFn]
  simp only [pow_two]

def Optimal (p : TripleIndex a b c) : Prop := ∀ q, J.cost p ≤ J.cost q

def weights (g : BlockId a b c T) : Weights T :=
  let X := J.x ∘ index J.ha g.1
  let Y := J.y ∘ index J.hb g.2.1
  let Z := J.z ∘ index J.hc g.2.2
  ⟨fun i j => intEdge (X i) (Y j), fun j k => intEdge (Y j) (Z k),
   fun k i => intEdge (Z k) (X i)⟩

def search (hT : 0 < T) : Search a b c T where
  pos := hT
  weights := J.weights
  lift g p := (index J.ha g.1 p.1, index J.hb g.2.1 p.2.1, index J.hc g.2.2 p.2.2)
  key := J.cost
  fallback := (⟨0, J.ha⟩, ⟨0, J.hb⟩, ⟨0, J.hc⟩)

/-- Embedding in the rationals at scale one agrees on the entire search,
including its signed weights, comparisons, lifts and default. -/
theorem rational_model (hT : 0 < T) :
    ∃ I : Input a b c d, I.Fits 1 ∧ I.search 1 hT = J.search hT ∧
      (∀ p, I.cost p = (J.cost p : ℚ)) ∧ I.Optimal = J.Optimal := by
  let I : Input a b c d :=
    ⟨fun i r => ↑(J.x i r), fun i r => ↑(J.y i r), fun i r => ↑(J.z i r),
      J.ha, J.hb, J.hc⟩
  have fit : I.Fits 1 := by
    refine ⟨Nat.one_pos, ?_, ?_, ?_⟩ <;> simp [I, FitsDen]
  have cast (p : TripleIndex a b c) : I.cost p = (J.cost p : ℚ) := by
    rw [J.cost_eq]
    simp only [Input.cost, score, I, Int.cast_sum, Int.cast_add, Int.cast_pow]
  have keys : I.key 1 = J.cost := by
    funext p
    apply Int.cast_injective (α := ℚ)
    rw [I.key_eq fit, cast, Nat.cast_one, one_pow, one_mul]
  have edges : I.weights 1 = J.weights (T := T) := by
    funext g
    simp only [Input.weights, I, weights, Function.comp_def, edge_int]
  refine ⟨I, fit, ?_, cast, ?_⟩
  · unfold Input.search search
    rw [keys, edges]
    rfl
  · funext p
    simp only [Input.Optimal, Optimal, cast, Int.cast_le]

end IntInput

#print axioms intEdge
#print axioms edge_int
#print axioms IntInput.cost
#print axioms IntInput.cost_eq
#print axioms IntInput.weights
#print axioms IntInput.search
#print axioms IntInput.rational_model

end CVPRelease.Split
