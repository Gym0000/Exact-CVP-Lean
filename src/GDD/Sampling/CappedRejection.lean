module

public import GDD.Prob.Product

/-! # Bounded rejection with a fallback, including its pathwise trial count -/

public section

noncomputable section

open scoped ENNReal

namespace GDD.Sampling

variable {α β : Type*}

/-- Read the attempt inputs in order, stopping on the first success. The first
component counts all attempts read, including the final successful one. -/
def firstAccepted (attempt : β → Option α) (fallback : α) : List β → ℕ × α
  | [] => (0, fallback)
  | b :: bs =>
    match attempt b with
    | some a => (1, a)
    | none =>
      let r := firstAccepted attempt fallback bs
      (r.1 + 1, r.2)

theorem firstAccepted_count_le (attempt : β → Option α) (fallback : α) (bs : List β) :
    (firstAccepted attempt fallback bs).1 ≤ bs.length := by
  induction bs with
  | nil => simp [firstAccepted]
  | cons b bs ih =>
    cases h : attempt b <;> simp [firstAccepted, h, ih]

theorem firstAccepted_mem (attempt : β → Option α) (fallback : α) (bs : List β) {S : Set α}
    (hf : fallback ∈ S) (h : ∀ b ∈ bs, ∀ x, attempt b = some x → x ∈ S) :
    (firstAccepted attempt fallback bs).2 ∈ S := by
  induction bs with
  | nil => exact hf
  | cons b bs ih =>
    cases he : attempt b with
    | none =>
      simpa [firstAccepted, he] using ih (fun a ha ↦ h a (List.mem_cons_of_mem _ ha))
    | some a =>
      simpa [firstAccepted, he] using h b List.mem_cons_self a he

/-- Run up to `J` independent attempts, using the fixed fallback on exhaustion. -/
def cappedRejection (attempt : PMF (Option α)) (fallback : α) : ℕ → PMF α
  | 0 => PMF.pure fallback
  | j + 1 => attempt.bind fun o ↦ o.elim (cappedRejection attempt fallback j) PMF.pure

theorem cappedRejection_eq_firstAccepted (roll : PMF β) (attempt : β → Option α) (fallback : α)
    (J : ℕ) :
    cappedRejection (roll.map attempt) fallback J =
      (Prob.iidList roll J).map (fun bs ↦ (firstAccepted attempt fallback bs).2) := by
  induction J with
  | zero => simp [cappedRejection, PMF.pure_map, firstAccepted]
  | succ j ih =>
    rw [cappedRejection, Prob.iidList_succ, PMF.bind_map, PMF.map_bind]
    congr 1
    funext b
    rw [PMF.map_comp]
    cases he : attempt b with
    | none => simpa [Function.comp_def, he, firstAccepted] using ih
    | some a =>
      simp only [Function.comp_def, he, firstAccepted, Option.elim_some]
      exact (PMF.map_const (p := Prob.iidList roll j) (b := a)).symm

theorem cappedRejection_succ_mass (attempt : PMF (Option α)) (fallback : α) (j : ℕ) (x : α) :
    (cappedRejection attempt fallback (j + 1) x).toReal =
      (attempt (some x)).toReal + (attempt none).toReal * (cappedRejection attempt fallback j x).toReal := by
  classical
  let K (o : Option α) := o.elim (cappedRejection attempt fallback j) PMF.pure
  rw [cappedRejection, Prob.bind_apply_toReal]
  have hsum := Prob.summable_weighted attempt (f := fun o ↦ (K o x).toReal)
    (fun _ ↦ ENNReal.toReal_nonneg) (fun o ↦ Prob.mass_le_one (K o) x)
  change (∑' o, (attempt o).toReal * (K o x).toReal) = _
  rw [hsum.tsum_eq_add_tsum_ite none, tsum_eq_single (some x)]
  · simp [K, add_comm]
  · intro o ho
    cases o with
    | none => simp
    | some y =>
      have hxy : x ≠ y := fun h ↦ ho (congrArg some h.symm)
      simp [K, PMF.pure_apply, hxy]

/-- The output law is the successful conditional law plus the timeout contribution. -/
theorem cappedRejection_mass (attempt : PMF (Option α)) (fallback : α) (target : PMF α)
    (h : ∀ x, (attempt (some x)).toReal = (1 - (attempt none).toReal) * (target x).toReal)
    (J : ℕ) (x : α) :
    (cappedRejection attempt fallback J x).toReal =
      (1 - (attempt none).toReal ^ J) * (target x).toReal +
      (attempt none).toReal ^ J * (PMF.pure fallback x).toReal := by
  induction J with
  | zero => simp [cappedRejection]
  | succ j ih => rw [cappedRejection_succ_mass, h x, ih, pow_succ]; ring

theorem tvDist_cappedRejection_target_le (attempt : PMF (Option α)) (fallback : α) (target : PMF α)
    (h : ∀ x, (attempt (some x)).toReal = (1 - (attempt none).toReal) * (target x).toReal) (J : ℕ) :
    Prob.tvDist (cappedRejection attempt fallback J) target ≤ (attempt none).toReal ^ J := by
  let r : ℝ := (attempt none).toReal ^ J
  have hr : 0 ≤ r := pow_nonneg ENNReal.toReal_nonneg _
  have heq (x : α) : (cappedRejection attempt fallback J x).toReal - (target x).toReal =
      r * ((PMF.pure fallback x).toReal - (target x).toReal) := by
    rw [cappedRejection_mass attempt fallback target h]
    dsimp [r]
    ring
  calc
    _ = r * Prob.tvDist (PMF.pure fallback) target := by
      rw [Prob.tvDist_def, Prob.tvDist_def]
      simp_rw [heq, abs_mul, abs_of_nonneg hr, tsum_mul_left]
      ring
    _ ≤ r := by simpa using mul_le_mul_of_nonneg_left (Prob.tvDist_le_one _ _) hr

theorem tvDist_cappedRejection_le (μ ν : PMF (Option α)) (fallback : α) (J : ℕ) :
    Prob.tvDist (cappedRejection μ fallback J) (cappedRejection ν fallback J) ≤
      (J : ℝ) * Prob.tvDist μ ν := by
  have h (p : PMF (Option α)) :
      cappedRejection p fallback J = (Prob.iidList p J).map (fun bs ↦ (firstAccepted id fallback bs).2) := by
    simpa only [PMF.map_id] using cappedRejection_eq_firstAccepted p id fallback J
  rw [h μ, h ν]
  exact (Prob.tvDist_map_le _ _ _).trans (Prob.tvDist_iidList_le _ _ _)

end GDD.Sampling

public section

namespace GDD.Sampling

variable {α : Type*}

theorem cappedRejection_zero_eq (attempt : PMF (Option α)) (fallback : α) :
    cappedRejection attempt fallback 0 = PMF.pure fallback := by
  rw [cappedRejection]

theorem cappedRejection_succ_eq (attempt : PMF (Option α)) (fallback : α) (j : ℕ) :
    cappedRejection attempt fallback (j + 1) =
      attempt.bind (fun o ↦ o.elim (cappedRejection attempt fallback j) PMF.pure) := by
  rw [cappedRejection]

end GDD.Sampling

public section

namespace GDD.Sampling

variable {α β : Type*}

theorem firstAccepted_nil_eq (attempt : β → Option α) (fallback : α) :
    firstAccepted attempt fallback [] = (0, fallback) := by
  rw [firstAccepted]

theorem firstAccepted_cons_eq (attempt : β → Option α) (fallback : α) (b : β) (bs : List β) :
    firstAccepted attempt fallback (b :: bs) =
      match attempt b with
      | some a => (1, a)
      | none =>
        let r := firstAccepted attempt fallback bs
        (r.1 + 1, r.2) := by
  rw [firstAccepted]
  cases attempt b <;> rfl

end GDD.Sampling
