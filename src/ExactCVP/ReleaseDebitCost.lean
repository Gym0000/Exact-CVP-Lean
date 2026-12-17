import ExactCVP.ReleaseDebitDraw

/-! # Real machine charges, including branch targets at arbitrary placements -/

namespace CVPRelease.Debit

open CVP.BlockSearch BudgetGate
open CVP.Parameters (Schedule)
open TileCount (Rows volume side countBits)
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

variable {P : Program} {s z : State} {j : ℕ}

private theorem step_charge {i : Instr} (live : s.halted = false)
    (fetch : P[s.pc]? = some i) (next : z ∈ (step P s).support) :
    z.time = s.time + instructionCost s.mem i := by
  cases i <;>
    simp only [step, FasterSVP.RAM.step, live, Bool.false_eq_true, ite_false, fetch] at next
  all_goals first
    | obtain rfl := (PMF.mem_support_pure_iff _ _).mp next
      rfl
    | obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp next
      rfl

private theorem run_time_mono (path : z ∈ (run P j s).support) : s.time ≤ z.time := by
  induction j generalizing z with
  | zero =>
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp path
    exact le_rfl
  | succ j ih =>
    rw [run_add] at path
    obtain ⟨a, pre, next⟩ := (PMF.mem_support_bind_iff _ _ _).mp path
    rw [run_one] at next
    apply (ih pre).trans
    cases live : a.halted with
    | true =>
      rw [step_halted _ _ live] at next
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp next
      exact le_rfl
    | false =>
      cases fetch : P[a.pc]? with
      | none =>
        simp only [step, FasterSVP.RAM.step, live, Bool.false_eq_true, ite_false, fetch] at next
        obtain rfl := (PMF.mem_support_pure_iff _ _).mp next
        exact le_rfl
      | some i =>
        rw [step_charge live fetch next]
        exact Nat.le_add_right ..

/-- Every charged instruction on every supported prefix fits in the total
elapsed time, with no restriction on the caller's entry clock or peak. -/
theorem charges_le_elapsed (h : run P j s = PMF.pure z) :
    AtSteps P j s (fun m op => instructionCost m op ≤ z.time - s.time) := by
  intro k before a ha live op fetch
  obtain ⟨b, hb⟩ := (step P a).support_nonempty
  have reached : b ∈ (run P (k+1) s).support := by
    rw [run_add]
    exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨a, ha, by rw [run_one]; exact hb⟩
  obtain ⟨y, hy⟩ := (run P (j-(k+1)) b).support_nonempty
  have endMem : y ∈ (run P j s).support := by
    rw [← Nat.add_sub_of_le before, run_add]
    exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨b, reached, hy⟩
  rw [h] at endMem
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp endMem
  have startLe := run_time_mono ha
  have endLe := run_time_mono hy
  have cost := step_charge live fetch hb
  omega

/-- Quadratic unit price of the local span. The address width includes
relocated jump targets as well as the fixed bank. -/
def unitPrice (n B p : ℕ) := price (9+p+7) (TileCount.wordWidth n (countBits B) 9 p)

theorem unit_le (c : Schedule) (n v : ℕ) (row : ℕ × ℕ) (Q pc : ℕ) :
    (window c n v row Q).unit (pc+42) ≤ unitPrice n (width c v row Q) (addressBits pc) := by
  have le : addressBits (pc+42) ≤ addressBits pc + 7 := by
    have old : pc < 2 ^ addressBits pc := Nat.size_le.mp le_rfl
    apply Nat.size_le.mpr
    rw [pow_add]
    omega
  have addr : addressBits (max 257 (pc+42)) ≤ 9 + addressBits pc + 7 := by
    rcases le_total 257 (pc+42) with a | a
    · rw [max_eq_right a]; omega
    · rw [max_eq_left a, show addressBits 257 = 9 by decide]; omega
  simp only [window, Window.unit, Window.env, localWindow, unitPrice, TileCount.wordWidth, price]
  exact Nat.add_le_add (by omega) (Nat.pow_le_pow_left (by omega) 2)

theorem physical_cost {c : Schedule} {n v Q : ℕ} {row : ℕ × ℕ}
    (span : Span (window c n v row Q) z.pc P s z j)
    (pc : z.pc = s.pc+42) (steps : j ≤ fuel n) :
    let B := width c v row Q
    let p := addressBits s.pc
    z.time - s.time ≤ unitPrice n B p * j ∧
    z.time - s.time ≤ timeBound n B p ∧
    AtSteps P j s (fun m op => instructionCost m op ≤ timeBound n B p) := by
  intro B p
  have time := span.time
  rw [pc] at time
  have paid : z.time - s.time ≤ unitPrice n B p * j :=
    le_trans (by omega : z.time - s.time ≤ (window c n v row Q).unit (s.pc+42) * j)
      (Nat.mul_le_mul_right _ (unit_le ..))
  have total : z.time - s.time ≤ timeBound n B p :=
    paid.trans (Nat.mul_le_mul_left _ steps)
  exact ⟨paid, total, fun i hi a ha live op fetch =>
    (charges_le_elapsed span.run i hi a ha live op fetch).trans total⟩

#print axioms charges_le_elapsed
#print axioms unit_le
#print axioms physical_cost

end CVPRelease.Debit
