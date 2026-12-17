import ExactCVP.EmitLoop
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
namespace Pilot.B

namespace Emit

theorem ids_card {u : ℕ} (f : Fin u → ℕ) (c : ℕ) :
    (ids f c).length = (Finset.univ.filter fun i => f i = c).card := by
  have nd : (ids f c).Nodup := (List.nodup_finRange u).filter _
  have eq : (ids f c).toFinset = Finset.univ.filter fun i => f i = c := by
    ext i
    simp [ids]
  rw [← List.toFinset_card_of_nodup nd, eq]

theorem total_ids_le {u : ℕ} (C : ℕ) (f : Fin u → ℕ) :
    (∑ c ∈ Finset.range C, (ids f c).length) ≤ u := by
  simp only [ids_card]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  exact (Finset.card_le_univ _).trans (by simp)

theorem scans_eq {u : ℕ} (C : ℕ) (f : Fin u → ℕ) :
    scans f 0 C = ∑ c ∈ Finset.range C, (ids f c).length := by
  unfold scans
  rw [← List.range_eq_range']
  induction C with
  | zero => simp
  | succ C ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

theorem remaining_eq {u : ℕ} (C : ℕ) (f g : Fin u → ℕ) :
    remaining f g 0 C = pairs C f g := by
  unfold remaining pairs
  rw [List.range_eq_range']

theorem pairs_length {u : ℕ} (C : ℕ) (f g : Fin u → ℕ) :
    (pairs C f g).length = cost C f g := by
  induction C with
  | zero => simp [pairs, cost]
  | succ C ih =>
    have next : pairs (C+1) f g = pairs C f g ++ (ids f C).product (ids g C) := by
      simp only [pairs, List.range_succ, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
    have len : ((ids f C).product (ids g C)).length = (ids f C).length * (ids g C).length :=
      List.length_product _ _
    rw [next, List.length_append, ih, len, cost, cost, Finset.sum_range_succ]

theorem cost_le {u : ℕ} (C : ℕ) (f g : Fin u → ℕ) : cost C f g ≤ u*u := by
  calc
    cost C f g ≤ ∑ c ∈ Finset.range C, (ids f c).length * u := by
      apply Finset.sum_le_sum
      intro c _
      apply Nat.mul_le_mul_left
      rw [ids_card]
      exact (Finset.card_le_univ _).trans (by simp)
    _ = (∑ c ∈ Finset.range C, (ids f c).length) * u := (Finset.sum_mul ..).symm
    _ ≤ u*u := Nat.mul_le_mul_right u (total_ids_le C f)

end Emit
end Pilot.B
