import ExactCVP.ReleaseDigitRAMCost

/-!
# Exact first fall-through

For the proof only, put the same relocated fragment after a prefix of
halts and omit the continuation. A live deterministic instruction in that
image must be in the fragment. Agreement on the fragment then transfers
every intermediate distribution to the actual caller.
-/

namespace CVPRelease.DigitRAM

open LinftySVP.Algorithm (Program State run run_one run_add step step_halt)
open LinftySVP.Algorithm.Structured (At)

variable {out n a base pc j k d : ℕ} {P : Program} {s v : State}

private def isolated (base : ℕ) : Program := List.replicate base .halt ++ program base

private theorem isolated_at (base : ℕ) : At (isolated base) base (program base) := by
  have h : At (isolated base) (0 + (List.replicate base (FasterSVP.RAM.Instr.halt)).length)
      (program base) := (At.self (isolated base)).right
  simpa only [List.length_replicate, zero_add] using h

private theorem isolated_inside (tr : WordTrace (isolated base) s k d)
    (hj : j < k) (hv : v ∈ (run (isolated base) j s).support) :
    base ≤ v.pc ∧ v.pc < base + 24 := by
  obtain ⟨live, op, fetch, det, _⟩ := tr j hj v hv
  have hi : v.pc < (isolated base).length := (List.getElem?_eq_some_iff.mp fetch).choose
  rw [isolated, List.length_append, List.length_replicate, program_length] at hi
  refine ⟨?_, hi⟩
  by_contra! lo
  have halt : (isolated base)[v.pc]? = some .halt := by
    rw [isolated, List.getElem?_append_left (by simpa using lo),
      List.getElem?_eq_getElem (by simpa using lo), List.getElem_replicate]
  obtain rfl := Option.some.inj (fetch.symm.trans halt)
  rw [run_one, step_halt _ _ live halt] at det
  have eq := congrArg (fun q : State => q.halted) ((PMF.mem_support_pure_iff _ _).mp
    (show (v.advance 1 v.pc v.mem true) ∈
      (PMF.pure (LinftySVP.Algorithm.deterministicState v .halt)).support by
        rw [← det]; exact (PMF.mem_support_pure_iff _ _).mpr rfl))
  exact Bool.noConfusion eq

private theorem placed_fetch (code : At P base (program base))
    (lo : base ≤ pc) (hi : pc < base+24) : P[pc]? = (isolated base)[pc]? := by
  have lt : pc-base < (program base).length := by rw [program_length]; omega
  have eq := (code _ lt).trans ((isolated_at base) _ lt).symm
  rwa [Nat.add_sub_of_le lo] at eq

private theorem agree (tr : WordTrace (isolated s.pc) s k d)
    (code : At P s.pc (program s.pc)) (hj : j ≤ k) :
    ∃ q : State, run P j s = PMF.pure q ∧ run (isolated s.pc) j s = PMF.pure q := by
  induction j with
  | zero => exact ⟨s, rfl, rfl⟩
  | succ j ih =>
    obtain ⟨q, left, right⟩ := ih (by omega)
    have hq : q ∈ (run (isolated s.pc) j s).support := by
      rw [right]
      exact (PMF.mem_support_pure_iff _ _).mpr rfl
    obtain ⟨lo, hi⟩ := isolated_inside tr hj hq
    obtain ⟨_, op, _, one, _⟩ := tr j hj q hq
    have eq : run P 1 q = run (isolated s.pc) 1 q := by
      simp only [run_one, step, FasterSVP.RAM.step, placed_fetch code lo hi]
    rw [run_add, run_add, left, right, PMF.pure_bind, PMF.pure_bind, eq, one]
    exact ⟨_, rfl, rfl⟩

/-- No earlier prefix is at the continuation, at a halted state, or in
any other caller code. The exact return has no padding after fall-through. -/
theorem before_return (sep : Separate out n) (args : Args out n a s.mem)
    (live : s.halted = false) (code : At P s.pc (program s.pc))
    (j : ℕ) (hj : j < ticks n) (v : State) (hv : v ∈ (run P j s).support) :
    v.halted = false ∧ s.pc ≤ v.pc ∧ v.pc < s.pc+24 := by
  have tr := word_safe sep args (isolated s.pc) s rfl live (isolated_at _)
  obtain ⟨_, left, right⟩ := agree tr code hj.le
  rw [left, ← right] at hv
  exact ⟨(tr j hj v hv).1, isolated_inside tr hj hv⟩

#print axioms isolated
#print axioms before_return

end CVPRelease.DigitRAM
