import ExactCVP.ReleaseFlagMulReuse

/-!
# Connection to a greedy iteration

The multiplier needs no lattice assumptions. This specialization relates
two calls to the rational state transition when the intervening physical
code delivers the size-reduction factor of the updated basis.
-/

namespace CVPRelease.FlagMul

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Layered.Main.Impl.ReduceBasis.Columns (addr Stored)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open GramCore (Data Column)
open Edge (FitsTable TableAt RowAt)
open PivotUse
local notation "Mem" => LinftySVP.Algorithm.Memory
local notation "widthOf" => LinftySVP.Algorithm.bits

open CVPBase (LLLState lllReducePass)

variable {W : Window} {m n x a b d wx wu wv : ℕ} {s u : Mem}
    {X : Data m n} {y : Column m} {U V : Tiny.Change n}

variable {D : ℤ} {A : Spec.Basis m n} {t : Fin m → ℚ}

/-- Interpret the entries at the actual return addresses with the original
common denominator. The target has the same scale and the same coordinates. -/
theorem Result.read (h : Result x a b d wx wu wv X y U V s u)
    (rep : GramRebase.Represents X y D A t) :
    (∀ j : Fin n, ∀ r : Fin m, (u (d + j.val*m + r.val) : ℚ) =
      D * (A * V.map (Int.castRingHom ℚ)) r j) ∧
    (∀ r : Fin m, (u (d+n*m+r.val) : ℚ) = D * t r) ∧
    (∀ i j : Fin n, u (square d m n + i.val*n + j.val) = ∑ k, U i k * V k j) := by
  refine ⟨?_,?_,?_⟩
  · intro j r
    rw [h.packed.col j r]
    exact (rep.right V).entry r j
  · intro r
    rw [h.packed.target r]
    exact (GramInteger.cast_apply y r).trans (congrFun rep.vector r)
  · intro i j
    exact (h.stored i j).trans Matrix.mul_apply

variable {state : LLLState m n} {i : Fin n} {C : Tiny.Change (n-i.val)}
    {c e wt budget : ℕ} {middle : Text} {E : Finset ℕ}

/-- Specialize the two physical calls to the pivot block and size pass.
The caller supplies a verified factor producer between the calls. No
determinant, rank, or success hypothesis enters this identity. -/
theorem greedy (l : Layout x a b d m n) (hc : 257 < c) (ctop : c+n*n ≤ e)
    (order : frontier d m n ≤ e) (room : frontier e m n ≤ W.hi)
    (h : Input x a b d X y state.change (FlagStep.block i C) s)
    (rep : GramRebase.Represents X y D state.basis t)
    (hx : GramRAM.Small wx X y) (hu : FitsTable wu state.change)
    (hv : FitsTable wv (FlagStep.block i C))
    (ht : FitsTable wt (lllReducePass (FlagStep.update state.basis i C)).2)
    (wide : width n (productWidth n wx wv) (productWidth n wu wv) wt ≤ (W.env 0).width)
    (mid : Between W middle budget E x a b d c e wx wu wv X y state.change (FlagStep.block i C)
      (lllReducePass (FlagStep.update state.basis i C)).2 s) :
    let B := GramRebase.multiply X (FlagStep.step state.basis i C).change
    let R := FlagStep.accumulate state i C
    Runs W (twiceText middle) s (ticks m n + (budget + ticks m n))
      (writes d m n ∪ (E ∪ writes e m n)) (fun z =>
        GramRAM.Packed z e B y ∧ Stored z (square e m n) R.change ∧
        GramRebase.Represents B y D R.basis t ∧
        GramRAM.Small (productWidth n (productWidth n wx wv) wt) B y ∧
        FitsTable (productWidth n (productWidth n wu wv) wt) R.change ∧
        z 216 = square e m n ∧ z 217 = frontier e m n) := by
  intro B R
  apply (twice_run l hc ctop order room h hx hu hv ht wide mid).result
  intro z _ out
  rw [← FlagStep.step_change] at out
  have coeff : R.change = state.change * (FlagStep.step state.basis i C).change := by
    simp only [R,FlagStep.accumulate,Tiny.cacheState_eq,Tiny.compose_eq]
  have basis : R.basis = (FlagStep.step state.basis i C).basis := by
    simp only [R,FlagStep.accumulate,Tiny.cacheState_eq]
  rw [coeff,basis,FlagStep.step_coordinates]
  exact ⟨out.1,out.2.1,rep.right _,out.2.2.1,out.2.2.2⟩

#print axioms Result.read
#print axioms greedy

end CVPRelease.FlagMul

