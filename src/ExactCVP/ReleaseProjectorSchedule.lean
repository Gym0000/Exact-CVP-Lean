import ExactCVP.ReleaseProjectorStep

/-!
# Iterating the exact search

Tabulate the squared lengths once. Each later search reads a suffix of the
same array. The correctness relation uses the actual projected matrices and
targets, so the cached computation can be used at every level of a chart.
-/

namespace CVPRelease.Projector

open RationalChart

variable {p m n : ℕ}

/-- Use the remaining length array and the variance returned by the preceding call. -/
def scheduleAux (n : ℕ) : ℕ → {m : ℕ} → (Fin m → ℚ) → ℚ → List ℕ
  | 0, _, _, _ => []
  | fuel + 1, _, xs, sSq =>
    let z := Next.step xs sSq n
    z.cut.val :: match z.variance with
      | none => []
      | some v => scheduleAux n fuel (Pick.suffixData xs z.cut.val) v

/-- The first cut can be zero. Every subsequent call removes a column or stops. -/
def schedule (A : Spec.Basis p m) (sSq : ℚ) (n : ℕ) : List ℕ :=
  scheduleAux n (m + 1) (Exact.tabulate (squares A)) sSq

/-- A nonempty chain of certified calls ending with the actual `none` branch.
Each transition passes both the projected target and the projected basis. -/
inductive Chain (n : ℕ) : Problem p → ℚ → List ℕ → Prop where
  | stop {D : Problem p} {sSq : ℚ}
      (H : StepSpec D.basis D.target sSq n (step D.basis sSq n))
      (hv : (step D.basis sSq n).variance = none) :
      Chain n D sSq [(step D.basis sSq n).cut.val]
  | more {D : Problem p} {sSq v : ℚ} {ks : List ℕ}
      (H : StepSpec D.basis D.target sSq n (step D.basis sSq n))
      (hv : (step D.basis sSq n).variance = some v)
      (rest : Chain n (D.cut (step D.basis sSq n).cut.val) v ks) :
      Chain n D sSq ((step D.basis sSq n).cut.val :: ks)

variable {D : Problem p} {sSq : ℚ} {ks : List ℕ}

theorem Chain.sum_eq (h : Chain n D sSq ks) : ks.sum = D.cols := by
  induction h with
  | stop H hv => exact List.sum_singleton.trans (H.stop.mp hv)
  | more H _ _ ih =>
    rw [List.sum_cons, ih]
    exact Nat.add_sub_of_le H.projection.le_cols

theorem Chain.final_input (h : Chain n D sSq ks) : ks.foldl Problem.cut D = D.cut D.cols := by
  rw [Problem.foldl_cut, h.sum_eq]

theorem Chain.head (h : Chain n D sSq ks) :
    ks.head? = some (step D.basis sSq n).cut.val := by
  cases h <;> rfl

/-- The only possible zero cut is the first one. -/
theorem Chain.tail_pos (h : Chain n D sSq ks) : ∀ k ∈ ks.tail, 0 < k := by
  induction h with
  | stop => simp
  | @more D sSq v ks H hv rest ih =>
    have hpos := (H.recurse hv).2.1
    have he := rest.head
    cases ks with
    | nil => cases he
    | cons a as =>
      have ha := Option.some.inj he
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hk'
      · rw [ha]
        exact hpos
      · exact ih k hk'

/-- Fuel is measured against the remaining dimension *after* the current cut. -/
theorem scheduleAux_spec (fuel : ℕ)
    (H : StepSpec D.basis D.target sSq n (step D.basis sSq n))
    (hf : D.cols - (step D.basis sSq n).cut.val < fuel) :
    let ks := scheduleAux n fuel (squares D.basis) sSq
    Chain n D sSq ks ∧ ks.length ≤ fuel := by
  induction fuel generalizing D sSq with
  | zero => exact (Nat.not_lt_zero _ hf).elim
  | succ fuel ih =>
    let z := step D.basis sSq n
    change D.cols - z.cut.val < fuel + 1 at hf
    rw [scheduleAux]
    dsimp only
    cases hv : (Next.step (squares D.basis) sSq n).variance with
    | none => exact ⟨.stop H hv, Nat.succ_le_succ (Nat.zero_le _)⟩
    | some v =>
      obtain ⟨ht, _⟩ := H.successor hv
      obtain ⟨_, hp, H'⟩ := H.recurse hv
      change z.cut.val < D.cols at ht
      change 1 ≤ (step (image D.basis z.cut.val) v n).cut.val at hp
      have hf' : D.cols - z.cut.val - (step (image D.basis z.cut.val) v n).cut.val < fuel :=
        by omega
      obtain ⟨hc, hlen⟩ := ih (D := D.cut z.cut.val) (sSq := v) H' hf'
      rw [← squares_image]
      exact ⟨.more H hv hc, Nat.succ_le_succ hlen⟩

/-- Termination is certified by a last call returning no variance, even when
the original basis has no columns. -/
theorem schedule_spec (D : Problem p) (sSq : ℚ) (h : Ready D.basis n)
    (hn : 0 < n) (hs : 0 < sSq) :
    let ks := schedule D.basis sSq n
    Chain n D sSq ks ∧ ks.length ≤ D.cols + 1 ∧ ks.sum = D.cols ∧
      (∀ k ∈ ks.tail, 0 < k) ∧ ks.foldl Problem.cut D = D.cut D.cols := by
  rw [schedule, Exact.tabulate_eq]
  have H := h.step D.target hn hs
  obtain ⟨hc, hlen⟩ := scheduleAux_spec (D := D) (D.cols + 1) H
    (Nat.lt_succ_of_le (Nat.sub_le _ _))
  exact ⟨hc, hlen, hc.sum_eq, hc.tail_pos, hc.final_input⟩

theorem schedule_empty (A : Spec.Basis p 0) (sSq : ℚ) (n : ℕ) :
    schedule A sSq n = [0] := by
  obtain ⟨ht, hv⟩ := Next.empty_step (squares A) sSq n
  rw [schedule, Exact.tabulate_eq, scheduleAux]
  rw [ht, hv]

#print axioms scheduleAux
#print axioms schedule
#print axioms Chain.sum_eq
#print axioms Chain.final_input
#print axioms Chain.head
#print axioms Chain.tail_pos
#print axioms scheduleAux_spec
#print axioms schedule_spec
#print axioms schedule_empty

end CVPRelease.Projector
