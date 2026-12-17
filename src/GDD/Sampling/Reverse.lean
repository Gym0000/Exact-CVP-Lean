module

/-
Copyright (c) 2026 SVP+DGS formalization contributors. All rights reserved.
Released under Apache 2.0 license.
-/

public import GDD.Prob.Kernel

/-! # Reverse sequential probability kernels -/

public section

open scoped ENNReal

namespace GDD.Sampling

variable {α : Type*}

/-- Draw the last coordinate first. The recursive kernel sees that draw via
`Fin.snoc`. Undrawn coordinates in the first call are filled with `a₀`. -/
noncomputable def reversePMF (a₀ : α) :
    (d : ℕ) → (Fin d → (Fin d → α) → PMF α) → PMF (Fin d → α)
  | 0, _ => PMF.pure (fun i => Fin.elim0 i)
  | d + 1, q => (q (Fin.last d) (fun _ => a₀)).bind fun a =>
      (reversePMF a₀ d (fun i z => q i.castSucc (Fin.snoc z a))).map fun z => Fin.snoc z a

/-- The kernel for coordinate `i` reads only the coordinates strictly after `i`. -/
def ReadsSuffix {d : ℕ} (q : Fin d → (Fin d → α) → PMF α) : Prop :=
  ∀ i z w, (∀ j, i < j → z j = w j) → q i z = q i w

theorem readsSuffix_iff {d : ℕ} (q : Fin d → (Fin d → α) → PMF α) :
    ReadsSuffix q ↔ ∀ i z w, (∀ j, i < j → z j = w j) → q i z = q i w := by
  unfold ReadsSuffix
  rfl

theorem reversePMF_succ_apply (a₀ : α) {d : ℕ}
    (q : Fin (d + 1) → (Fin (d + 1) → α) → PMF α) (z : Fin (d + 1) → α) :
    reversePMF a₀ (d + 1) q z = q (Fin.last d) (fun _ => a₀) (z (Fin.last d)) *
      reversePMF a₀ d (fun i w => q i.castSucc (Fin.snoc w (z (Fin.last d)))) (Fin.init z) := by
  classical
  rw [reversePMF, PMF.bind_apply, tsum_eq_single (z (Fin.last d))]
  · congr 1
    rw [PMF.map_apply, tsum_eq_single (Fin.init z)]
    · simp
    · intro w hw
      have hne : Fin.snoc w (z (Fin.last d)) ≠ z := by
        intro h
        apply hw
        simpa using congrArg Fin.init h
      simp [Ne.symm hne]
  · intro a ha
    have hne (w : Fin d → α) : Fin.snoc w a ≠ z := by
      intro h
      exact ha (by simpa using congrFun h (Fin.last d))
    simp [PMF.map_apply, fun w => Ne.symm (hne w)]

/-- Reverse sequential draws have the product of the corresponding conditional masses. -/
theorem reversePMF_apply (a₀ : α) (d : ℕ) (q : Fin d → (Fin d → α) → PMF α)
    (hq : ReadsSuffix q) (z : Fin d → α) :
    reversePMF a₀ d q z = ∏ i, q i z (z i) := by
  induction d with
  | zero => simp [reversePMF, PMF.pure_apply, Subsingleton.elim z (fun i => Fin.elim0 i)]
  | succ d ih =>
    rw [reversePMF_succ_apply]
    have hq' : ReadsSuffix (fun i w => q i.castSucc (Fin.snoc w (z (Fin.last d)))) := by
      intro i w v h
      apply hq
      intro j
      refine Fin.lastCases ?_ (fun k => ?_) j
      · intro _; simp
      · intro hj
        simpa using h k (by simpa using hj)
    rw [ih _ hq', Fin.prod_univ_castSucc]
    have hl : q (Fin.last d) (fun _ => a₀) = q (Fin.last d) z :=
      hq _ _ _ (fun j hj => (not_lt_of_ge (Fin.le_last j) hj).elim)
    simp only [hl, Fin.snoc_init_self, Fin.init]
    exact mul_comm _ _

/-- Uniform TV error bounds at each draw add, including at adaptive suffixes. -/
theorem tvDist_reversePMF_le (a₀ : α) (d : ℕ) (q r : Fin d → (Fin d → α) → PMF α)
    (ε : Fin d → ℝ) (h : ∀ i z, Prob.tvDist (q i z) (r i z) ≤ ε i) :
    Prob.tvDist (reversePMF a₀ d q) (reversePMF a₀ d r) ≤ ∑ i, ε i := by
  induction d with
  | zero => simp [reversePMF]
  | succ d ih =>
    let kq (a : α) : PMF (Fin (d + 1) → α) :=
      (reversePMF a₀ d (fun i z => q i.castSucc (Fin.snoc z a))).map
        (fun (z : Fin d → α) => Fin.snoc z a)
    let kr (a : α) : PMF (Fin (d + 1) → α) :=
      (reversePMF a₀ d (fun i z => r i.castSucc (Fin.snoc z a))).map
        (fun (z : Fin d → α) => Fin.snoc z a)
    have hk (a : α) : Prob.tvDist (kq a) (kr a) ≤ ∑ i : Fin d, ε i.castSucc :=
      (Prob.tvDist_map_le _ _ _).trans (ih _ _ _ (fun i z => h i.castSucc (Fin.snoc z a)))
    rw [reversePMF, reversePMF, Fin.sum_univ_castSucc]
    exact (Prob.tvDist_bind_le_add _ _ kq kr (fun a _ ↦ hk a)).trans
      (by linarith only [h (Fin.last d) (fun _ => a₀)])

end GDD.Sampling
