import ExactCVP.ReleaseWinnerRAMRun

namespace CVPRelease.WinnerRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open StableLast (Area)
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU, bits → bitCount,
  addressBits → addrBits, run → execute
open LinftySVP.Algorithm.Structured renaming At → AtPC, fragment → codeAt
open LinftySVP.Algorithm.Structured.Op renaming instruction → instr, eval → evalOp,
  writeAddress → opWrite

/-! # Actual time and temporary widths on every supported prefix -/

open LinftySVP.Algorithm renaming Instr → Ins, instructionCost → cost, step → cpuStep
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (writeTarget step_outside)

variable {W : Window} {m : Mem} {L k j : ℕ} {P : Prog} {s z : CPU} {op : Ins}

def tempWidth (W : Window) := operandWidth W + 1

/-- Arbitrarily wide background words are allowed. A changed word fits
the temporary bound, including an addition or subtraction result. -/
def Temporaries (W : Window) (m v : Mem) : Prop :=
  ∀ a, v a = m a ∨ bitCount (v a) ≤ tempWidth W

theorem operandWidth_eq (W : Window) : operandWidth W = W.width + addrBits W.hi + 2 := by
  simp [operandWidth, Window.env]

theorem bitPrice_eq (W : Window) (L : ℕ) :
    bitPrice W L = 1 + 3 * addrBits (max W.hi L) + 2 * (W.width + addrBits W.hi + 2) := by
  rw [bitPrice, operandWidth_eq, addressWidth]

theorem Priced.written (h : Priced W L m op) (pc a : ℕ) (hit : writeTarget m op = some a) :
    bitCount ((op.exec pc m).2 a) ≤ tempWidth W := by
  obtain ⟨basic, _, words⟩ := h
  cases op <;> simp [light, writeTarget] at basic hit
  all_goals
    subst a
    simp [operands] at words
    simp only [FasterSVP.RAM.Instr.exec, Finsupp.update_apply]
  · exact words.trans (Nat.le_succ _)
  · exact bits_add_bound _ _ words.1 words.2
  · exact bits_sub_bound _ _ words.1 words.2
  · exact words.2.trans (Nat.le_succ _)
  · exact words.2.trans (Nat.le_succ _)

theorem Priced.advance (h : Priced W L s.mem op) (live : s.halted = false)
    (fetch : P[s.pc]? = some op) (hz : z ∈ (cpuStep P s).support) :
    z.time = s.time + cost s.mem op ∧ z.mem = (op.exec s.pc s.mem).2 := by
  have basic := h.1
  cases op <;> simp [light] at basic
  all_goals
    simp only [cpuStep, FasterSVP.RAM.step, live, Bool.false_eq_true, ite_false, fetch] at hz
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hz
    exact ⟨rfl, rfl⟩

theorem step_bound (ok : s.halted = false → ∀ op, P[s.pc]? = some op → Priced W L s.mem op)
    (hz : z ∈ (cpuStep P s).support) :
    z.time ≤ s.time + bitPrice W L ∧ Temporaries W s.mem z.mem := by
  by_cases stopped : s.halted = true
  · rw [LinftySVP.Algorithm.step_halted _ _ stopped] at hz
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hz
    exact ⟨Nat.le_add_right .., fun _ => .inl rfl⟩
  have live := Bool.eq_false_iff.mpr stopped
  cases fetch : P[s.pc]? with
  | none =>
    simp only [cpuStep, FasterSVP.RAM.step, live, Bool.false_eq_true, ite_false, fetch] at hz
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hz
    exact ⟨Nat.le_add_right .., fun _ => .inl rfl⟩
  | some i =>
    have priced := ok live i fetch
    obtain ⟨charge, mem⟩ := priced.advance live fetch hz
    refine ⟨charge.le.trans (Nat.add_le_add_left priced.cost_le _), ?_⟩
    intro a
    by_cases hit : writeTarget s.mem i = some a
    · exact .inr (by rw [mem]; exact priced.written _ _ hit)
    · apply Or.inl
      apply step_outside P s z a _ hz
      intro _ other found
      rw [fetch] at found
      exact (Option.some.inj found) ▸ hit

theorem prefix_bound (meter : AtSteps P k s (Priced W L)) (hj : j ≤ k)
    (hz : z ∈ (execute P j s).support) :
    z.time ≤ s.time + bitPrice W L * j ∧ Temporaries W s.mem z.mem := by
  induction j generalizing z with
  | zero =>
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hz
    exact ⟨by simp, fun _ => .inl rfl⟩
  | succ j ih =>
    rw [LinftySVP.Algorithm.run_add] at hz
    obtain ⟨v, hv, hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    rw [LinftySVP.Algorithm.run_one] at hz
    obtain ⟨time, before⟩ := ih (by omega) hv
    obtain ⟨next, step⟩ := step_bound (meter j hj v hv) hz
    refine ⟨by rw [Nat.mul_succ]; omega, ?_⟩
    intro a
    rcases step a with eq | small
    · rw [eq]
      exact before a
    · exact .inr small

#print axioms Priced.written
#print axioms prefix_bound

end CVPRelease.WinnerRAM
