import ExactCVP.ReleaseDigitRAMDownstream

/-! # Boundary runs from arbitrary old scratch, return and array contents -/

namespace CVPRelease.DigitRAM.Test

open LinftySVP.Algorithm (Memory Program State run)
open LinftySVP.Algorithm.Structured (At SameOutside)
open RSA.RAM.Lib (rg)
open RSA.RAM.Lib.Compose (Runs mem_rg)
open Backsolve (digits)

/-- A caller supplies only the three argument cells. -/
noncomputable def entry (m : Memory) (out n a : ℕ) : Memory :=
  ((m.update 210 n).update 211 a).update 212 out

theorem args (m : Memory) (out n a : ℕ) : Args out n a (entry m out n a) := by
  constructor <;> simp [entry, Finsupp.update_apply]

/-- An empty output interval may even begin at the return register. -/
theorem empty (m : Memory) (a : ℕ) :
    Runs (machineWindow 220 0 a) text (entry m 220 0 a) 10 fixed (fun u =>
      u 220 = 1 ∧ u 21 = 0 ∧ u 23 = 220 ∧ SameOutside fixed (entry m 220 0 a) u) := by
  obtain ⟨u, path, h⟩ := exact_run (concrete_layout (separate_empty 220) a) (args m 220 0 a)
  rw [show writes 220 0 = fixed by simp [writes, rg]] at path
  exact path.runs ⟨h.count, h.endpoints.left, h.endpoints.ptr, path.frame⟩

/-- A single position, with the output at the last address before the scratch bank. -/
theorem singleton (m : Memory) :
    Runs (machineWindow 19 1 2) text (entry m 19 1 2) 25 (writes 19 1) (fun u =>
      u 19 = 1 ∧ u 220 = 3 ∧ u 22 = 1 ∧ u 23 = 20) := by
  have sep : Separate 19 1 := by
    apply Finset.disjoint_left.mpr
    intro x h g
    rw [mem_rg] at h
    rw [Finset.mem_union, mem_fixed, mem_rg] at g
    omega
  obtain ⟨_, path, h⟩ := exact_run (concrete_layout sep 2) (args m 19 1 2)
  exact path.runs ⟨(h.values 0).trans (by decide), h.count, h.endpoints.radius, h.endpoints.ptr⟩

def five (a : ℕ) (m : Memory) (x₀ x₁ x₂ x₃ x₄ : ℤ) : Prop :=
  Runs (machineWindow 257 5 a) text (entry m 257 5 a) 85 (writes 257 5) (fun u =>
    u 257 = x₀ ∧ u 258 = x₁ ∧ u 259 = x₂ ∧ u 260 = x₃ ∧ u 261 = x₄ ∧
    u 220 = 2025 ∧ u 211 = (a : ℤ) ∧ u 23 = 262 ∧ u 22 = 4)

theorem five_run (a : ℕ) (m : Memory) :
    five a m (digits 5 a 0) (digits 5 a 1) (digits 5 a 2) (digits 5 a 3) (digits 5 a 4) := by
  obtain ⟨_, path, h⟩ := exact_run (concrete_layout (separate_high (by decide)) a)
    (args m 257 5 a)
  exact path.runs ⟨h.values 0, h.values 1, h.values 2, h.values 3, h.values 4,
    h.count, h.args.ordinal, h.endpoints.ptr, h.endpoints.radius⟩

theorem initial (m : Memory) : five 0 m (-1) (-1) (-2) (-2) (-4) := five_run 0 m
theorem middle (m : Memory) : five 425 m 1 (-1) 0 2 (-3) := five_run 425 m
theorem last (m : Memory) : five 2024 m 1 1 2 2 4 := five_run 2024 m
theorem at_bound (m : Memory) : five 2025 m (-1) (-1) (-2) (-2) (-4) := five_run 2025 m

/-- The ordinal can require many more bits than the count. -/
theorem overflow (m : Memory) : five (425 + 2025 * 2^80) m 1 (-1) 0 2 (-3) :=
  five_run _ m

/-- The actual caller has three leading instructions and a halt after the
fragment. Control returns to that halt without executing it. -/
def caller : Program := [.halt, .halt, .halt] ++ (program 3 ++ [.halt])

theorem relocated (s : State) (pc : s.pc = 3) (live : s.halted = false)
    (input : Args 257 5 425 s.mem) :
    ∃ z : State, run caller 85 s = PMF.pure z ∧ z.pc = 27 ∧ z.halted = false ∧
      z.mem 220 = 2025 ∧ z.mem 257 = 1 ∧ z.mem 259 = 0 ∧ z.mem 261 = -3 ∧
      z.time ≤ s.time + tickPrice 257 5 425 27 * 85 := by
  have at3 : At caller s.pc (program s.pc) := by
    rw [pc]
    exact (At.self caller).right.left
  obtain ⟨z, h⟩ := execution (separate_high (by decide)) input live at3
  have cost := h.bounds.2
  rw [pc] at cost
  exact ⟨z, h.span.run, h.next.trans (by rw [pc]), h.live, h.result.count,
    h.result.values 0, h.result.values 2, h.result.values 4, cost⟩

#print axioms empty
#print axioms singleton
#print axioms initial
#print axioms middle
#print axioms last
#print axioms at_bound
#print axioms overflow
#print axioms caller
#print axioms relocated

end CVPRelease.DigitRAM.Test
