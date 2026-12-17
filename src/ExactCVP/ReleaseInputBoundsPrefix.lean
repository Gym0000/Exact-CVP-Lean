import ExactCVP.ReleaseInputBoundsCore

/-! # Unfinished greedy histories and their exact call counts -/

namespace CVPRelease.InputBounds

open Spec (Basis cvpBits answer)
open LinftySVP.Algorithm (Program)
open CVP.Parameters (Cost)

variable {m n k : ℕ} {B : Basis m n} {S : Program} {U : Cost} {x : Greedy.Tapes n}

theorem future_empty (hk : k ≤ n)
    (hx : x ∈ (Greedy.history B (Driver.rounds n) S U k).support)
    (i : Fin n) (hi : k ≤ i.val) : x i = [] := by
  induction k generalizing x with
  | zero =>
    rw [Greedy.history, PMF.mem_support_pure_iff] at hx
    rw [hx]
  | succ k ih =>
    let j : Fin n := ⟨k, hk⟩
    rw [Greedy.history_succ B j, PMF.mem_support_bind_iff] at hx
    obtain ⟨y, hy, h⟩ := hx
    obtain ⟨ys, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp h
    have ne : i ≠ j := Fin.ne_of_gt hi
    rw [Greedy.record, Function.update_of_ne ne]
    exact ih (Nat.le_of_lt hk) hy (Nat.le_of_lt hi)

/-- Every supported partial history has a supported continuation. Its
earlier replies are unchanged as ordered lists, including rejections. -/
theorem extension_iff (hk : k ≤ n) :
    x ∈ (Greedy.history B (Driver.rounds n) S U k).support ↔
      ∃ y, Realized B S U y ∧ x = takeBatches y k := by
  constructor
  · intro hx
    have extend (j : ℕ) (hkj : k ≤ j) (hj : j ≤ n) :
        ∃ y ∈ (Greedy.history B (Driver.rounds n) S U j).support,
          ∀ i : Fin n, i.val < k → y i = x i := by
      induction j, hkj using Nat.le_induction with
      | base => exact ⟨x, hx, fun _ _ => rfl⟩
      | succ j hkj ih =>
        obtain ⟨y, hy, same⟩ := ih (Nat.le_of_lt hj)
        let i : Fin n := ⟨j, hj⟩
        obtain ⟨ys, mem⟩ :=
          (Greedy.batch S U (Driver.rounds n) (Greedy.query B y i)).support_nonempty
        rw [Greedy.history_succ B i]
        refine ⟨Greedy.record y i ys, (PMF.mem_support_bind_iff ..).mpr
          ⟨y, hy, (PMF.mem_support_map_iff ..).mpr ⟨ys, mem, rfl⟩⟩, ?_⟩
        intro a ha
        rw [Greedy.record, Function.update_of_ne (show a ≠ i from Fin.ne_of_lt (ha.trans_le hkj))]
        exact same a ha
    obtain ⟨y, hy, same⟩ := extend n hk le_rfl
    refine ⟨y, history_iff.mp hy, ?_⟩
    funext i
    unfold takeBatches
    split
    · exact (same i (by assumption)).symm
    · exact future_empty hk hx i (by omega)
  · rintro ⟨y, hy, rfl⟩
    exact hy.batches hk

theorem quota_take (B : Basis m n) (x : Greedy.Tapes n) (k : ℕ) :
    wireQuota B (takeBatches x k) ≤ wireQuota B x := by
  rw [wireQuota_eq, wireQuota_eq]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i.val < k
  · have eq : Greedy.query B (takeBatches x k) i = Greedy.query B x i := by
      unfold Greedy.query
      rw [Greedy.replay_congr B (x := takeBatches x k) (y := x)
        (j := i.val) (fun _ h => ite_eq_left (h.trans hi))]
    rw [eq, show takeBatches x k i = x i from ite_eq_left hi]
  · rw [show takeBatches x k i = [] from ite_eq_right hi, List.length_nil, zero_mul]
    exact Nat.zero_le _

theorem count_take (hy : Realized B S U x) (hk : k ≤ n) :
    (∑ i : Fin n, (takeBatches x k i).length) = k * Driver.rounds n := by
  induction k with
  | zero => simp [takeBatches]
  | succ k ih =>
    let j : Fin n := ⟨k, hk⟩
    have len (i : Fin n) : (takeBatches x (k+1) i).length =
        (takeBatches x k i).length + if i = j then Driver.rounds n else 0 := by
      by_cases he : i = j
      · subst i
        simp only [takeBatches, show j.val = k from rfl, Nat.lt_succ_self,
          lt_self_iff_false, ite_true, ite_false, List.length_nil, zero_add, (hy j).1]
      · have ne : i.val ≠ k := fun e => he (Fin.ext e)
        simp only [takeBatches, ite_eq_right he, add_zero,
          show i.val < k + 1 ↔ i.val < k by omega]
    simp only [len, Finset.sum_add_distrib, ih (Nat.le_of_lt hk), Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Nat.succ_mul]

/-- The cut's own stored history, without charging any later calls. -/
theorem prefix_history (hB : LinearIndependent ℚ B.col) (t : Fin m → ℚ) (hk : k ≤ n)
    (hx : x ∈ (Greedy.history B (Driver.rounds n) S U k).support) :
    let L := (cvpBits B t).length
    BeforeTables B t (Greedy.replay B x k) L k ∧
    (∑ i, (x i).length) = k * Driver.rounds n ∧
    k * Driver.rounds n ≤ W L ∧ wireQuota B x ≤ W L ∧
    ∀ i : Fin n, Step B x L i ∧
      (∀ z, some z ∈ x i → (answer z).length ≤ W L ∧ ∀ j, 2 * (z j).natAbs.size + 3 ≤ W L) := by
  obtain ⟨y, hy, rfl⟩ := (extension_iff hk).mp hx
  have orig := input hB t
  have all := orig.history hy
  refine ⟨orig.beforeTables (orig.state _ _), count_take hy hk,
    (Nat.mul_le_mul_right _ hk).trans all.calls, (quota_take ..).trans all.quota, ?_⟩
  intro i
  refine ⟨orig.step _ _, fun z hz => all.replies i z ?_⟩
  unfold takeBatches at hz
  split at hz
  · exact hz
  · contradiction

#print axioms future_empty
#print axioms extension_iff
#print axioms quota_take
#print axioms count_take
#print axioms prefix_history

end CVPRelease.InputBounds
