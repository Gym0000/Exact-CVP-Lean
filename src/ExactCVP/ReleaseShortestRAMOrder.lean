import ExactCVP.ReleaseGreedy
import ExactCVP.ReleaseScoreRAM
import ExactCVP.ReleaseSVPBoost

/-! A stable scan over physical IDs. The initial ID participates in the fold too,
so that the logical input is exactly the column tape followed by the reply tape. -/

namespace CVPRelease.ShortestRAM

variable {u : ℕ}

/-- A zero entry never displaces the incumbent. -/
def contest (f : Fin u → ℤ) (i j : Fin u) : Fin u :=
  if 0 < f j ∧ f j < f i then j else i

def leader (f : Fin u → ℤ) (hu : 0 < u) (cut : ℕ) : Fin u :=
  ((List.finRange u).take cut).foldl (contest f) ⟨0,hu⟩

theorem leader_step (f : Fin u → ℤ) (hu : 0 < u) (j : Fin u) :
    leader f hu (j.val+1) = contest f (leader f hu j.val) j := by
  unfold leader
  rw [List.take_succ_eq_append_getElem (show j.val < (List.finRange u).length by simp)]
  simp

theorem leader_one (f : Fin u → ℤ) (hu : 0 < u) : leader f hu 1 = ⟨0,hu⟩ := by
  rw [leader_step f hu ⟨0,hu⟩]
  simp [leader, contest]

/-- This distinguishes even identical rows stored at different positions. -/
structure FirstPositive (f : Fin u → ℤ) (cut : ℕ) (i : Fin u) : Prop where
  seen : i.val < cut
  positive : 0 < f i
  minimal : ∀ j : Fin u, j.val < cut → 0 < f j → f i ≤ f j
  first : ∀ j : Fin u, j.val < cut → f i = f j → i.val ≤ j.val

theorem FirstPositive.step {f : Fin u → ℤ} {i j : Fin u}
    (h : FirstPositive f j.val i) : FirstPositive f (j.val+1) (contest f i j) := by
  unfold contest
  split
  · next better =>
    refine ⟨by omega, better.1, ?_, ?_⟩
    · intro a ha hp
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ ha) with lt | eq
      · exact better.2.le.trans (h.minimal _ lt hp)
      · rw [Fin.ext eq]
    · intro a _ eq
      by_contra! lt
      exact (better.2.trans_le (h.minimal a lt (eq ▸ better.1))).ne eq
  · next keep =>
    refine ⟨Nat.lt_succ_of_lt h.seen, h.positive, ?_, ?_⟩
    · intro a ha hp
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ ha) with lt | eq
      · exact h.minimal a lt hp
      · have e := Fin.ext eq
        subst a
        omega
    · intro a ha eq
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ ha) with lt | he
      · exact h.first a lt eq
      · exact h.seen.le.trans he.ge

theorem leader_spec (f : Fin u → ℤ) (hu : 0 < u) (start : 0 < f ⟨0,hu⟩)
    {cut : ℕ} (pos : 0 < cut) (bound : cut ≤ u) : FirstPositive f cut (leader f hu cut) := by
  induction cut with
  | zero => omega
  | succ t ih =>
    by_cases zero : t = 0
    · subst t
      rw [leader_one]
      refine ⟨by simp, start, ?_, fun _ _ _ => Nat.zero_le _⟩
      intro a ha _
      rw [show a = ⟨0,hu⟩ from Fin.ext (Nat.lt_one_iff.mp ha)]
    · rw [leader_step f hu ⟨t,bound⟩]
      exact FirstPositive.step (j := ⟨t,bound⟩) (ih (by omega) (by omega))

#print axioms leader
#print axioms leader_spec

end CVPRelease.ShortestRAM
