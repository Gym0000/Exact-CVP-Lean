import ExactCVP.ReleaseExportBounds

/-!
# What a bounded-time path can observe

These lemmas concern the existing RAM, including its random-bit instruction.
If two memories agree on all words affordable in the first execution,
the second execution can follow the same instructions and coin outcomes.
Overwriting an expensive word cannot reveal its previous value.
-/

namespace CVPRelease.Export

open LinftySVP.Algorithm

variable {B k j : ℕ} {m u : Memory} {s t v : State} {P : Program}

/-- One-sided agreement allows large words to have arbitrary counterparts. -/
def Affordable (B : ℕ) (m u : Memory) : Prop :=
  ∀ a, bits (m a) ≤ B → m a = u a

theorem Affordable.update (h : Affordable B m u) (a : ℕ) (z : ℤ) :
    Affordable B (m.update a z) (u.update a z) := by
  intro i
  by_cases eq : i = a
  · simp [eq]
  · simpa only [Finsupp.update_apply, ite_eq_right eq] using h i

theorem Affordable.exec (h : Affordable B m u) (i : Instr) (pc : ℕ)
    (cost : instructionCost m i ≤ B) :
    (i.exec pc m).1 = (i.exec pc u).1 ∧
    Affordable B (i.exec pc m).2 (i.exec pc u).2 := by
  cases i with
  | const d z => exact ⟨rfl, h.update d z⟩
  | randBit _ | halt => exact ⟨rfl, h⟩
  | jmpPos a target =>
    change 1 + addressBits a + addressBits target + bits (m a) ≤ B at cost
    simp only [FasterSVP.RAM.Instr.exec, h a (by omega), true_and]
    exact h
  | load d a =>
    change 1 + addressBits d + addressBits a + bits (m a) + bits (m (m a).toNat) ≤ B at cost
    have ptr := h a (by omega)
    have val := h (m a).toNat (by omega)
    simp only [FasterSVP.RAM.Instr.exec, ← ptr, val, true_and]
    exact h.update _ _
  | store a b =>
    change 1 + addressBits a + addressBits b + bits (m a) + bits (m b) ≤ B at cost
    simp only [FasterSVP.RAM.Instr.exec, h a (by omega), h b (by omega), true_and]
    exact h.update _ _
  | add d a b | sub d a b =>
    change 1 + addressBits d + addressBits a + addressBits b + bits (m a) + bits (m b) ≤ B at cost
    simp only [FasterSVP.RAM.Instr.exec, h a (by omega), h b (by omega), true_and]
    exact h.update _ _
  | mul d a b | ediv d a b | emod d a b =>
    change 1 + addressBits d + addressBits a + addressBits b +
      (bits (m a)+1)*(bits (m b)+1) ≤ B at cost
    rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at cost
    simp only [FasterSVP.RAM.Instr.exec, h a (by omega), h b (by omega), true_and]
    exact h.update _ _

/-- A path returning live could not have halted at an earlier observation. -/
theorem live_before (path : t ∈ (run P k s).support) (live : t.halted = false) :
    s.halted = false := by
  cases hs : s.halted with
  | false => rfl
  | true =>
    rw [run_halted P k s hs, PMF.mem_support_pure_iff] at path
    rw [path, hs] at live
    contradiction

theorem time_mono (path : t ∈ (run P k s).support) : s.time ≤ t.time := by
  induction k generalizing s with
  | zero =>
    obtain rfl : t = s := (PMF.mem_support_pure_iff ..).mp path
    exact le_rfl
  | succ k ih =>
    obtain ⟨v, step, tail⟩ := (PMF.mem_support_bind_iff ..).mp path
    apply le_trans _ (ih tail)
    unfold FasterSVP.RAM.step at step
    split at step
    · obtain rfl := (PMF.mem_support_pure_iff ..).mp step
      exact le_rfl
    · split at step
      · obtain rfl := (PMF.mem_support_pure_iff ..).mp step
        exact le_rfl
      · obtain rfl := (PMF.mem_support_pure_iff ..).mp step
        exact Nat.le_add_right ..
      · obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp step
        exact Nat.le_add_right ..
      · obtain rfl := (PMF.mem_support_pure_iff ..).mp step
        exact Nat.le_add_right ..

theorem match_step (ag : Affordable B s.mem u) (start : s.pc = v.pc)
    (live : s.halted = false) (other : v.halted = false) (mem : v.mem = u)
    (path : t ∈ (step P s).support) (ends : t.halted = false) (cost : t.time ≤ B) :
    ∃ y ∈ (step P v).support, y.halted = false ∧ t.pc = y.pc ∧ Affordable B t.mem y.mem := by
  subst u
  cases fetch : P[s.pc]? with
  | none =>
    simp [step, FasterSVP.RAM.step, live, fetch] at path
    subst t
    contradiction
  | some i =>
    have fetch' : P[v.pc]? = some i := start ▸ fetch
    by_cases halt : i = .halt
    · subst i
      rw [step_halt P s live fetch, PMF.mem_support_pure_iff] at path
      subst t
      contradiction
    by_cases coin : ∃ d, i = .randBit d
    · obtain ⟨d, rfl⟩ := coin
      rw [← run_one, Fresh.coin_run live fetch] at path
      obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff ..).mp path
      rw [← run_one, Fresh.coin_run other fetch']
      exact ⟨_, (PMF.mem_support_map_iff ..).mpr ⟨b, hb, rfl⟩, rfl,
        congrArg (· + 1) start, ag.update _ _⟩
    · have det : ∀ d, i ≠ .randBit d := fun d eq => coin ⟨d, eq⟩
      rw [step_deterministic P s i live fetch halt det, PMF.mem_support_pure_iff] at path
      subst t
      rw [step_deterministic P v i other fetch' halt det]
      change s.time + instructionCost s.mem i ≤ B at cost
      obtain ⟨pc, next⟩ := ag.exec i s.pc (by omega)
      rw [start] at pc next
      refine ⟨_, (PMF.mem_support_pure_iff ..).mpr rfl, rfl, ?_, ?_⟩
      · change (i.exec s.pc s.mem).1 = (i.exec v.pc v.mem).1
        rwa [start]
      · change Affordable B (i.exec s.pc s.mem).2 (i.exec v.pc v.mem).2
        rwa [start]

/-- The bound is on the actual final clock. This suffices for inputs at
`init`, whose clock is zero, and allows arbitrary sparse peaks. -/
theorem match_run (ag : Affordable B s.mem v.mem) (start : s.pc = v.pc)
    (other : v.halted = false) (path : t ∈ (run P k s).support)
    (ends : t.halted = false) (cost : t.time ≤ B) :
    ∃ y ∈ (run P k v).support, y.halted = false ∧ t.pc = y.pc ∧ Affordable B t.mem y.mem := by
  induction k generalizing s v with
  | zero =>
    obtain rfl : t = s := (PMF.mem_support_pure_iff ..).mp path
    exact ⟨v, (PMF.mem_support_pure_iff ..).mpr rfl, other, start, ag⟩
  | succ k ih =>
    have live := live_before path ends
    obtain ⟨a, step, tail⟩ := (PMF.mem_support_bind_iff ..).mp path
    obtain ⟨b, hb, bl, bp, ba⟩ := match_step ag start live other rfl step
      (live_before tail ends) ((time_mono tail).trans cost)
    obtain ⟨y, hy, out⟩ := ih ba bp bl tail
    exact ⟨y, (PMF.mem_support_bind_iff ..).mpr ⟨b, hb, hy⟩, out⟩

end CVPRelease.Export
