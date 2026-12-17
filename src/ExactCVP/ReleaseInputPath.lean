import ExactCVP.ReleaseInputCode

/-!
# Transporting a bounded path and its write set

A bound on the final memory alone would lose information about temporary
writes. We transport each actual fetch, including the dynamic store address,
and compose the resulting prefixes in the original host program.
-/

namespace CVPRelease.Input

open Pilot.Relay
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open CVPBase.RAM (Path permitted)
open RSA.RAM.Lib.Compose (writePrefix_append)

variable {P : LinftySVP.Algorithm.Program} {s t : LinftySVP.Algorithm.State}
  {m u : LinftySVP.Algorithm.Memory} {e b limit rate k : ℕ}

/-- Run a certified path in its original host, starting with any live clocks. -/
theorem path_run_old (h : Path (lower P) limit rate e m b u k)
    (pc : s.pc = e) (mem : s.mem = m) (live : s.halted = false) :
    ∃ z, LinftySVP.Algorithm.run P k s = PMF.pure z ∧ z.pc = b ∧ z.mem = u ∧
      z.halted = false ∧ z.time ≤ s.time + k * rate := by
  obtain ⟨v, law, out, data, running, pay⟩ := h.run_eq (toLatticeState s) pc mem live
  refine ⟨toFasterState v, ?_, out, data, running, pay⟩
  exact (run_back P k (toLatticeState s)).symm.trans
    ((congrArg (PMF.map toFasterState) law).trans (PMF.pure_map _ _))

private theorem one_write {i : CVPMachine.RAM.Instr}
    (fetch : (lower P)[e]? = some i) (pc : s.pc = e) (mem : s.mem = m)
    (safe : ∀ a, writeTarget m (raiseInstr i) = some a → a < limit) :
    WritePrefix P s 1 (Finset.range limit) := by
  intro j hj v hv _ op found a hit
  obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
  have eq : v = s := (PMF.mem_support_pure_iff _ _).mp hv
  subst v
  rw [← pc, lower_fetch, found, Option.map_some, Option.some.injEq] at fetch
  rw [← fetch, raise_lowerInstr, ← mem] at safe
  exact Finset.mem_range.mpr (safe a hit)

/-- The footprint is certified at every supported intermediate state, even
for an indirect store followed by a later overwrite of the same cell. -/
theorem path_writes (h : Path (lower P) limit rate e m b u k)
    (pc : s.pc = e) (mem : s.mem = m) (live : s.halted = false) :
    WritePrefix P s k (Finset.range limit) := by
  induction h generalizing s with
  | @one _ _ _ _ i fetch ok _ _ =>
    apply one_write fetch pc mem
    cases i <;> simp [permitted] at ok <;> simp [raiseInstr, writeTarget, ok]
  | store fetch ptr bound _ =>
    apply one_write fetch pc mem
    simp [raiseInstr, writeTarget, ptr, bound]
  | seq first _ ih₁ ih₂ =>
    obtain ⟨v, law, pos, data, running, _⟩ := path_run_old first pc mem live
    exact writePrefix_append law (ih₁ pc mem live) (ih₂ pos data running)

/-- The same state, including accumulated costs, starts the fresh suffix law. -/
theorem continue_run (law : LinftySVP.Algorithm.run P k s = PMF.pure t) (fuel : ℕ) :
    LinftySVP.Algorithm.run P (k + fuel) s = LinftySVP.Algorithm.run P fuel t := by
  rw [LinftySVP.Algorithm.run_add, law, PMF.pure_bind]

/-- Well-formedness is inherited by every supported result, at arbitrary fuel. -/
theorem run_wellFormed (well : LinftySVP.Algorithm.WellFormed s)
    (ht : t ∈ (LinftySVP.Algorithm.run P k s).support) : LinftySVP.Algorithm.WellFormed t := by
  induction k generalizing s with
  | zero =>
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp ht
    exact well
  | succ k ih =>
    obtain ⟨v, hv, tail⟩ := (PMF.mem_support_bind_iff _ _ _).mp ht
    exact ih (LinftySVP.Algorithm.step_wellFormed P _ v well hv) tail

end CVPRelease.Input

#print axioms CVPRelease.Input.path_run_old
#print axioms CVPRelease.Input.path_writes
#print axioms CVPRelease.Input.continue_run
