import ExactCVP.ReleaseWalkCore

/-! # Error accumulation along a single adaptive transcript -/

namespace CVPRelease.Walk

open scoped ENNReal
variable {P : ℕ}

/-- The kernel has an error bound on each legal instance individually. -/
def Accurate (K : Kernel P) (η : ℝ) : Prop :=
  ∀ q, Valid q → ((K q).toOuterMeasure {b | ¬(b = true ↔ Yes q)}).toReal ≤ η

/-- Matrix form of the kernel contract, with the same side conditions
and orientation as the public triangle specification. -/
theorem accurate_iff (K : Kernel P) (η : ℝ) :
    Accurate K η ↔ ∀ (A B C : Spec.Edge P), 2 ≤ P →
      Spec.Bounded A → Spec.Bounded B → Spec.Bounded C →
      ((K (A,B,C)).toOuterMeasure {b | ¬(b = true ↔ Spec.Zero A B C)}).toReal ≤ η :=
  ⟨fun ok A B C hp ha hb hc => ok (A,B,C) ⟨hp,ha,hb,hc⟩,
   fun ok q hq => ok q.1 q.2.1 q.2.2 hq.1 hq.2.1 hq.2.2.1 hq.2.2.2⟩

/-- The complement of a singleton includes every possible failure mode. -/
theorem miss_mass {α : Type} (p : PMF α) (a : α) :
    (p.toOuterMeasure {x | x ≠ a}).toReal = 1 - (p a).toReal := by
  have total : p.toOuterMeasure {x | x ≠ a} + p a = 1 := by
    rw [← p.toOuterMeasure_apply_singleton a, PMF.toOuterMeasure_apply,
      PMF.toOuterMeasure_apply, ← tsum_add]
    refine (tsum_congr fun x => ?_).trans p.tsum_coe
    by_cases h : x = a <;> simp [Set.indicator, h]
  have finite : p.toOuterMeasure {x | x ≠ a} ≠ ⊤ := by
    rw [PMF.toOuterMeasure_apply]
    exact p.tsum_coe_indicator_ne_top _
  have eq := congrArg ENNReal.toReal total
  rw [ENNReal.toReal_add finite (p.apply_ne_top a), ENNReal.toReal_one] at eq
  exact eq_sub_of_add_eq eq

/-- The truth bit is used only by the analysis of a single branch. -/
noncomputable def truth (q : Query P) : Bool := by
  classical
  exact decide (Yes q)

theorem truth_iff (q : Query P) : truth q = true ↔ Yes q := by
  classical
  simp [truth]

variable {K : Kernel P} {η : ℝ}

theorem Accurate.nonneg (ok : Accurate K η) (hp : 2 ≤ P) : 0 ≤ η := by
  let z : Spec.Edge P := fun _ _ => 0
  have bz : Spec.Bounded z := fun _ _ => Nat.zero_le _
  exact ENNReal.toReal_nonneg.trans (ok (z,z,z) ⟨hp,bz,bz,bz⟩)

theorem Accurate.hit (ok : Accurate K η) {q : Query P} (hq : Valid q) :
    1 - η ≤ (K q (truth q)).toReal := by
  have err := ok q hq
  have event : {b : Bool | ¬(b = true ↔ Yes q)} = {b | b ≠ truth q} := by
    ext b
    simp only [Set.mem_ofPred_eq, ← truth_iff]
    cases b <;> cases truth q <;> decide
  rw [event, miss_mass] at err
  linarith only [err]

/-- Keep one term of the bind. The union bound charges the first miss
and the conditional loss after a hit, with no premise on other continuations. -/
theorem bind_hit {α β : Type} {p : PMF α} {f : α → PMF β} {a : α} {y : β}
    {e d : ℝ} (first : 1 - e ≤ (p a).toReal) (next : 1 - d ≤ (f a y).toReal) :
    1 - (e + d) ≤ (p.bind f y).toReal := by
  have le : p a * f a y ≤ p.bind f y := by
    rw [PMF.bind_apply]
    exact le_tsum (fun x => p x * f x y) a
  have real_le := ENNReal.toReal_mono ((p.bind f).apply_ne_top y) le
  rw [ENNReal.toReal_mul] at real_le
  have bound {γ : Type} (μ : PMF γ) (x : γ) : (μ x).toReal ≤ 1 := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top (μ.coe_le_one x)
  nlinarith only [first, next, real_le,
    mul_nonneg (sub_nonneg.mpr (bound p a)) (sub_nonneg.mpr (bound (f a) y))]

namespace Tree

variable {α : Type}

/-- The replay trace exists without requiring the kernel to take that trace. -/
theorem replay_trace (t : Tree P α) (answer : Query P → Bool) :
    ∃ xs, t.Trace xs (t.replay answer) ∧ ∀ qb ∈ xs, qb.2 = answer qb.1 := by
  induction t with
  | leaf a => exact ⟨[], .leaf a, by simp⟩
  | call q f ih =>
    obtain ⟨xs, tr, hs⟩ := ih (answer q)
    refine ⟨(q,answer q) :: xs, .call tr, ?_⟩
    intro qb h
    rcases List.mem_cons.mp h with rfl | h
    · rfl
    · exact hs qb h

/-- Induct on one transcript. No probability estimate is needed anywhere
in the subtree following the opposite answer. -/
theorem Trace.hit {t : Tree P α} {xs : List (Query P × Bool)} {y : α}
    (tr : t.Trace xs y) (ok : Accurate K η)
    (correct : ∀ qb ∈ xs, Valid qb.1 ∧ qb.2 = truth qb.1) :
    1 - xs.length * η ≤ (t.eval K y).toReal := by
  induction tr with
  | leaf a => simp [eval]
  | @call q f b xs a _ ih =>
    obtain ⟨hq, hb⟩ := correct (q,b) List.mem_cons_self
    have first : 1 - η ≤ (K q b).toReal := by
      change b = truth q at hb
      rw [hb]
      exact ok.hit hq
    have next := ih fun qb h => correct qb (List.mem_cons_of_mem _ h)
    rw [eval, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm _ η]
    exact bind_hit first next

theorem eval_replay (t : Tree P α) (ok : Accurate K η) (legal : t.Legal)
    (hp : 2 ≤ P) {n : ℕ} (budget : t.depth ≤ n) :
    1 - n * η ≤ (t.eval K (t.replay truth)).toReal := by
  obtain ⟨xs, tr, hb⟩ := t.replay_trace truth
  have le : (xs.length : ℝ) ≤ n := by exact_mod_cast tr.length_le.trans budget
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_right le (ok.nonneg hp)) 1).trans
    (tr.hit ok fun qb h => ⟨tr.valid legal qb h, hb qb h⟩)

end Tree
end CVPRelease.Walk
