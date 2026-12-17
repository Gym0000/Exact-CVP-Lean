import ExactCVP.ReleaseTinyRequest

/-!
# Cardinality and branch counts

Distinct offsets fix different coordinates. Descendants retain that coordinate,
so the leaf count is also the cardinality after transport by a unimodular change.
Only enumeration nodes are counted here.
-/

namespace CVPRelease.Tiny

open Spec CVPBase
open CVP.SmallRank (Triangular enumerateWith localRadius Adjacent)

variable {m n : ℕ} (T : Triangular n)

/-- Coordinates outside the recursive prefix never change. -/
theorem suffix_fixed (k : ℕ) (x y : Coeff n)
    (hy : y ∈ enumerateWith T localRadius k x) (i : Fin n) (hi : k ≤ i.val) :
    y i = x i := by
  induction k generalizing x with
  | zero =>
    rw [enumerateWith, List.mem_singleton] at hy
    rw [hy]
  | succ k ih =>
    have hk : k < n := by omega
    rw [enumerateWith, dite_eq_left hk] at hy
    obtain ⟨_, _, h⟩ := List.mem_flatMap.mp hy
    rw [ih _ h (by omega), Function.update_of_ne]
    intro he
    have : i.val = k := congrArg Fin.val he
    omega

theorem enumerate_nodup (k : ℕ) (hk : k ≤ n) (x : Coeff n) :
    (enumerateWith T localRadius k x).Nodup := by
  induction k generalizing x with
  | zero => simp [enumerateWith]
  | succ k ih =>
    let i : Fin n := ⟨k,hk⟩
    let a := round (T.center i x)
    let child := fun (r : ℕ) => Function.update x i (a + (r : ℤ) - localRadius k)
    have fixed (r : ℕ) (y : Coeff n) (h : y ∈ enumerateWith T localRadius k (child r)) :
        y i = a + (r : ℤ) - localRadius k := by
      exact (suffix_fixed T k _ _ h i le_rfl).trans (Function.update_self ..)
    rw [enumerateWith, dite_eq_left (show k < n from hk), List.nodup_flatMap]
    refine ⟨fun _ _ => ih (by omega) _, List.Pairwise.imp ?_ List.nodup_range⟩
    intro r s hrs
    apply List.disjoint_left.mpr
    intro y hr hs
    have eq := (fixed r y hr).symm.trans (fixed s y hs)
    exact hrs (by omega)

theorem branches_bound {k : ℕ} (hk : k < n) :
    branches k ≤ 2 * 2^((n-1)/2) + 1 := by
  simp only [branches, window, Nat.pow_eq]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
    (by omega))) _

theorem branches_ge (k : ℕ) : 3 ≤ branches k := by
  have h : 0 < 2^(k/2) := Nat.pow_pos (by decide)
  rw [branches, window, Nat.pow_eq]
  omega

/-- The rank-only product counts all leaves. The geometric bound also pays
for every internal node, including the root, without a depth multiplier. -/
theorem nodes_bound (k : ℕ) : 2 * nodeCount k + 1 ≤ 3 * leafCount k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [nodeCount, leafCount]
    have le := Nat.mul_le_mul_left (branches k) ih
    have h := branches_ge k
    nlinarith

theorem leafCount_le (n : ℕ) : leafCount n ≤ (2 * 2^((n-1)/2) + 1)^n := by
  rw [leafCount_eq]
  calc
    _ ≤ ∏ _ ∈ Finset.range n, (2 * 2^((n-1)/2) + 1) := by
      exact Finset.prod_le_prod (fun i hi => branches_bound (Finset.mem_range.mp hi))
    _ = _ := by rw [Finset.prod_const, Finset.card_range]

variable (q : Request m n)

/-- The exact size and visit count of any accepted request, with no premise
on its change matrix. -/
theorem Request.counts {r : Search n} (hr : q.search = some r) :
    r.leaves.length = leafCount n ∧ r.leaves.Nodup ∧
    r.visits = nodeCount n ∧ 2 * r.visits + 1 ≤ 3 * leafCount n := by
  rw [Request.search] at hr
  split at hr
  · rename_i ok
    obtain ⟨hc, adj⟩ := (checked_iff q.basis).mp ok
    cases Option.some.inj hr
    rw [visits_eq _ _ _ _ le_rfl, explore_eq _ _ hc adj]
    exact ⟨(CVP.SmallRank.length_with _ _ n le_rfl _).trans (leafCount_eq n).symm,
      enumerate_nodup _ n le_rfl _, rfl, nodes_bound n⟩
  · contradiction

theorem Request.cardinality (hc : LinearIndependent ℚ q.basis.col) (adj : Adjacent q.basis)
    (hu : |q.change.det| = 1) :
    q.candidates.Nodup ∧ q.candidates.toFinset.card = leafCount n := by
  have hs := q.search_eq hc adj
  obtain ⟨len, nd, _⟩ := q.counts hs
  have hd := nd.map (push_injective hu)
  rw [Request.candidates, hs]
  exact ⟨hd, (List.toFinset_card_of_nodup hd).trans ((List.length_map ..).trans len)⟩

#print axioms Request.counts
#print axioms Request.cardinality

end CVPRelease.Tiny

