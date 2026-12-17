import ExactCVP.ReleaseSVPBoostHistory

/-!
# Finite support and stable observation budgets

The cap confines even unsuccessful accepted tuples to a finite box.
Finiteness then propagates through every continuation, even for a plan
whose set of possible matrix descriptions is infinite.
-/

namespace CVPRelease.SVPBoost

open Spec (Basis Coeff svpBits)
open LinftySVP.Algorithm (Program State run_fuel_independent init loadBits execute bits)
open CVP.Parameters (Cost)

variable {α β : Type} {S : Program} {T U m n k u : ℕ} {Q : Basis m n}

theorem coordinate_width {C : ℕ} {z : Coeff n}
    (h : (∑ j, (2 * bits (z j) + 2)) + 1 ≤ C) (i : Fin n) :
    2 * bits (z i) + 3 ≤ C := by
  have term := Finset.single_le_sum (f := fun j => 2 * bits (z j) + 2)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- Finiteness comes from the output cap alone, without a solver promise. -/
theorem kernel_finite (S : Program) (x : List Bool) (T : ℕ) (pos : 0 < n) :
    (Decode.kernel S x T n).support.Finite := by
  let N := 2 ^ (x.length ^ 2 / 2)
  let box : Set (Coeff n) := {z | ∀ i, z i ∈ Set.Icc (-(N : ℤ)) (N : ℤ)}
  have hb : box.Finite := Set.Finite.pi' (fun _ => Set.finite_Icc _ _)
  refine ((hb.image some).insert none).subset ?_
  rintro (_ | z) hz
  · exact Set.mem_insert _ _
  · have sum := Decode.kernel_widths pos hz
    refine Set.mem_insert_of_mem _ ⟨z, ?_, rfl⟩
    intro i
    have le : 2 * (z i).natAbs.size + 3 ≤ x.length^2 := coordinate_width sum i
    have small : (z i).natAbs < N := Nat.size_le.mp (by omega)
    rw [Set.mem_Icc]
    omega

theorem finite_bind (p : PMF α) (K : α → PMF β) (hp : p.support.Finite)
    (hk : ∀ a ∈ p.support, (K a).support.Finite) : (p.bind K).support.Finite := by
  rw [PMF.support_bind]
  exact hp.biUnion hk

theorem tapes_finite (S : Program) (Q : Basis m n) (T k : ℕ) (pos : 0 < n) :
    (tapes S Q T k).support.Finite := by
  induction k with
  | zero => rw [tapes_zero, PMF.support_pure]; exact Set.finite_singleton _
  | succ k ih =>
    rw [tapes_succ]
    apply finite_bind _ _ (kernel_finite _ _ _ pos)
    intro a _
    rw [PMF.support_map]
    exact ih.image _

theorem output_finite (S : Program) (Q : Basis m n) (T k : ℕ) (pos : 0 < n) (tie : Tie n) :
    (output S Q T k pos tie).support.Finite := by
  rw [output, PMF.support_map]
  exact (tapes_finite _ _ _ _ pos).image _

theorem Plan.finite (p : Plan α u) (S : Program) (τ : Cost) (k : ℕ) :
    (p.run S τ k).support.Finite := by
  induction p with
  | done => rw [Plan.run, PMF.support_pure]; exact Set.finite_singleton _
  | ask q rank next ih =>
    rw [Plan.run_ask]
    apply finite_bind _ _ (tapes_finite _ _ _ _ q.pos)
    intro xs _
    rw [PMF.support_map]
    exact (ih xs _).image _

/-- Extra fuel observes exactly the same vector tape, including the
rejecting replies and ties. The original per-path cost bound still holds. -/
theorem later (sol : Trial S Q T) (le : T ≤ U) (k : ℕ) :
    paths S Q U k = paths S Q T k ∧ tapes S Q U k = tapes S Q T k ∧
    (∀ pos tie, output S Q U k pos tie = output S Q T k pos tie) ∧
    ∀ ss ∈ (paths S Q U k).support, Costs S Q T k ss := by
  have guest : execute S (svpBits Q) (U+1) = execute S (svpBits Q) (T+1) :=
    run_fuel_independent S (init (loadBits (svpBits Q))) (Nat.succ_le_succ le)
      (fun s hs => (sol.1 s hs).1)
  have eq : paths S Q U k = paths S Q T k := by rw [paths, paths, guest]
  have tape : tapes S Q U k = tapes S Q T k := by rw [← paths_map, eq, paths_map]
  exact ⟨eq, tape, fun _ _ => by rw [output, output, tape],
    fun _ hs => path_costs sol (eq ▸ hs)⟩

#print axioms coordinate_width
#print axioms finite_bind
#print axioms kernel_finite
#print axioms tapes_finite
#print axioms output_finite
#print axioms Plan.finite
#print axioms later

end CVPRelease.SVPBoost
