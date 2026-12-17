import ExactCVP.ReleaseScalarTape

/-! # Streaming first acceptance and its path semantics -/

namespace CVPRelease.Scalar
open GDD.Sampling

/-- Tail-recursive scan. The counter is the number of attempted blocks, including
invalid indices. Its value is not an execution time. -/
def scanFrom {n : ℕ} (step : Fin n → Option ℤ) (fallback : ℤ) :
    (left done : ℕ) → done + left ≤ n → ℕ × ℤ
  | 0, done, _ => (done, fallback)
  | left + 1, done, fit =>
    match step ⟨done, Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos _)) fit⟩ with
    | some k => (done + 1, k)
    | none => scanFrom step fallback left (done + 1)
        (Nat.le_trans (Nat.le_of_eq (Nat.succ_add done left)) fit)

/-- Evaluate only as many consecutive blocks as are needed. -/
def scan {w : ℕ} (step : Tape w → Option ℤ) (fallback : ℤ) (n : ℕ) (x : Tape (n * w)) :
    ℕ × ℤ :=
  scanFrom (fun i : Fin n => step (chunk x i)) fallback n 0 (Nat.le_of_eq (Nat.zero_add n))

private theorem scanFrom_spec {α : Type} {n : ℕ} (f : Fin n → α)
    (a : α → Option ℤ) (z : ℤ) (left done : ℕ) (fit : done + left ≤ n) :
    scanFrom (fun i => a (f i)) z left done fit =
      let l := List.ofFn fun j : Fin left =>
        f ⟨done + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _) fit⟩
      let r := firstAccepted a z l
      (done + r.1, r.2) := by
  induction left generalizing done with
  | zero => simp [scanFrom, firstAccepted_nil_eq]
  | succ left ih =>
    have next : done + 1 + left ≤ n := by omega
    have now : done < n := by omega
    have tail :
        (fun j : Fin left => f ⟨done + j.succ.val, by omega⟩) =
        (fun j : Fin left => f ⟨done + 1 + j.val, by omega⟩) := by
      funext j
      apply congrArg f
      apply Fin.ext
      simp
      omega
    simp only [List.ofFn_succ, tail, firstAccepted_cons_eq, scanFrom, Fin.val_zero, Nat.add_zero]
    cases e : a (f ⟨done, now⟩) with
    | some k => rfl
    | none =>
      rw [ih (done + 1) next]
      simp [Nat.add_assoc, Nat.add_comm 1]

/-- The operational counter and value agree with GDD's list semantics on each tape. -/
theorem scan_eq_firstAccepted {α : Type} {w : ℕ} (f : Tape w → α)
    (a : α → Option ℤ) (z : ℤ) (n : ℕ) (x : Tape (n * w)) :
    scan (fun u => a (f u)) z n x = firstAccepted a z (blocks f n x) := by
  have e := scanFrom_spec (fun i : Fin n => f (chunk x i)) a z n 0 (by omega)
  simpa [scan, blocks] using e

/-- A rejected prefix is counted in full, irrespective of why it failed. -/
theorem rejected_prefix {α : Type} (a : α → Option ℤ) (z : ℤ) (p t : List α)
    (hp : ∀ u ∈ p, a u = none) :
    firstAccepted a z (p ++ t) =
      (p.length + (firstAccepted a z t).1, (firstAccepted a z t).2) := by
  induction p with
  | nil => simp
  | cons u p ih =>
    have hu := hp u List.mem_cons_self
    have hr := ih (fun v hv => hp v (List.mem_cons_of_mem u hv))
    simp [firstAccepted_cons_eq, hu, hr, Nat.add_assoc, Nat.add_comm 1]

theorem first_success {α : Type} (a : α → Option ℤ) (z : ℤ) (p t : List α) (u : α) (k : ℤ)
    (hp : ∀ v ∈ p, a v = none) (hu : a u = some k) :
    firstAccepted a z (p ++ u :: t) = (p.length + 1, k) := by
  rw [rejected_prefix a z p _ hp, firstAccepted_cons_eq, hu]

theorem exhausted {α : Type} (a : α → Option ℤ) (z : ℤ) (l : List α)
    (hl : ∀ u ∈ l, a u = none) :
    firstAccepted a z l = (l.length, z) := by
  simpa [firstAccepted_nil_eq] using rejected_prefix a z l [] hl

end CVPRelease.Scalar
