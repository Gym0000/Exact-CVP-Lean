import ExactCVP.ReleaseWeighAllRational

/-!
# Constant scores, ties, and the one-row case

Equality is equality of values. The signed pairs of tied rows can differ.
-/

namespace CVPRelease.WeighAll

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open ScalarBounds (ratBits ratBits_le)
open IntegerTable (build rowText rowWrites RowInputs coinWidth)
open Suffix (minimum lookup)

namespace Boundary

variable {W : Window} {m : Memory} {a d c N b w t : ℕ} {v : Fin N → Fraction} {Q : Fraction}

theorem equal_weight (hN : 0 < N) (hQ : 0 < Q.value)
    (eq : ∀ i j, values v i = values v j) (b : ℕ) (i : Fin N) :
    lookup (build (values v) hN Q.value b) i = 2^b := by
  obtain ⟨j, hj⟩ := (Suffix.minimum_spec (values v) hN).2
  exact IntegerTable.lookup_min _ _ _ _ hQ i (hj.trans (eq j i))

theorem equal_prefix (hN : 0 < N) (hQ : 0 < Q.value)
    (eq : ∀ i j, values v i = values v j) (b : ℕ) (k : ℕ) (hk : k ≤ N) :
    Prefix.mass (weights (build (values v) hN Q.value b)) k = k * 2^b := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : k < (weights (build (values v) hN Q.value b)).length := by simpa using hk
    rw [Prefix.mass_succ h, ih (by omega), Nat.succ_mul]
    simp only [weights, List.getElem_ofFn, equal_weight hN hQ eq]

/-- Simultaneous values of all physical cells and both endpoints. -/
theorem all_equal (layout : FullLayout W a d c N) (wide : width w t b ≤ W.width)
    (hN : 0 < N) (hQ : 0 < Q.value) (hv : ∀ i, fieldBits (v i) ≤ w)
    (ht : fieldBits Q ≤ t) (hb : 0 < b) (input : Inputs m a d b v Q)
    (addr : m 223 = (c : ℤ)) (eq : ∀ i j, values v i = values v j) :
    Runs W fullText m (fullTicks N b) (fullWrites d c N)
      (fun u => (∀ i : Fin N, u (d+i.val) = (2 : ℤ)^b ∧
        u (c+i.val) = ((i.val+1 : ℕ) : ℤ) * 2^b) ∧ u 25 = (N : ℤ)*2^b) := by
  apply (full_runs layout wide hN hQ hv ht hb input addr).result
  intro u _ r
  have cells (i : Fin N) : u (c+i.val) = ((i.val+1 : ℕ) : ℤ) * 2^b := by
    rw [r.cell]
    change (Prefix.mass _ _ : ℤ) = _
    rw [equal_prefix hN hQ eq b _ i.isLt, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  constructor
  · intro i
    refine ⟨?_, cells i⟩
    rw [r.table.cell, equal_weight hN hQ eq, Nat.cast_pow, Nat.cast_ofNat]
  · rw [← r.last, cells ⟨N-1, by omega⟩]
    simp only [Nat.sub_add_cancel hN]

theorem singleton {x : Fin 1 → Fraction} (layout : FullLayout W a d c 1)
    (wide : width w t b ≤ W.width) (hQ : 0 < Q.value) (hx : fieldBits (x 0) ≤ w)
    (ht : fieldBits Q ≤ t) (hb : 0 < b) (input : Inputs m a d b x Q)
    (addr : m 223 = (c : ℤ)) :
    Runs W fullText m (fullTicks 1 b) (fullWrites d c 1)
      (fun u => u d = (2 : ℤ)^b ∧ u c = (2 : ℤ)^b ∧ u 25 = (2 : ℤ)^b) := by
  have sizes : ∀ i, fieldBits (x i) ≤ w := fun i => (Subsingleton.elim (0 : Fin 1) i) ▸ hx
  have eq : ∀ i j, values x i = values x j := fun i j => congrArg _ (Subsingleton.elim i j)
  apply (all_equal layout wide (by decide) hQ sizes ht hb input addr eq).result
  rintro z _ ⟨cells, last⟩
  simpa using And.intro (cells 0).1 (And.intro (cells 0).2 last)

end Boundary

#print axioms Boundary.all_equal
#print axioms Boundary.singleton

end CVPRelease.WeighAll
