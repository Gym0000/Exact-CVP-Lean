import ExactCVP.ReleaseTagsLoads

/-!
# Signed checks and exact operand charges

The accumulator is a bit at every loop head. The other factor in the
accumulator product is a squared quotient of magnitude at most one.
-/

namespace CVPRelease.Tags

open Guest LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm (Program Memory State bits addressBits instructionCost)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

variable {out pc : ℕ} {s : State} {P : Program} {m : Memory} {a z : ℤ}

def checkCost (a z : ℤ) : ℕ :=
  (25 + bits z + bits z) +
  ((25 + bits (z+z) + 2) +
  ((25 + 2 * (bits (z+z-3) + 1)) +
  ((25 + (bits (sign z) + 1) * (bits (sign z) + 1)) +
   (25 + (bits a + 1) * (bits (sign z * sign z) + 1)))))

def finishCost (a z : ℤ) : ℕ :=
  (25 + bits (sign z) + 1) +
  ((25 + (bits (sign z + 1) + 1) * 3) +
   (25 + (bits a + 1) * (bits ((sign z + 1) / 2) + 1)))

theorem check_charge (c : Constants m) (acc : m 225 = a) (tag : m 234 = z) :
    Address.blockCharge checkOps m = checkCost a z := by
  simp [checkOps, Address.blockCharge, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.instruction,
    LinftySVP.Algorithm.Structured.Op.eval, instructionCost, FasterSVP.RAM.Instr.cost,
    Finsupp.update_apply, acc, tag, c.one, c.three]
  rfl

theorem check_touches (low : 240 ≤ out) (m : Memory) : Export.touches out checkOps m = [] := by
  simp [checkOps, Export.touches, Export.high, memoryAddresses, Named.Op.lower,
    LinftySVP.Algorithm.Structured.Op.instruction, show ¬ out ≤ 225 by omega,
    show ¬ out ≤ 229 by omega, show ¬ out ≤ 230 by omega, show ¬ out ≤ 232 by omega,
    show ¬ out ≤ 234 by omega, show ¬ out ≤ 235 by omega]

theorem check_eval (c : Constants m) (acc : m 225 = a) (tag : m 234 = z) :
    evalBlock checkOps m 225 = keep a z ∧ evalBlock checkOps m 229 = sign z ∧
    evalBlock checkOps m 228 = m 228 := by
  simp [checkOps, evalBlock, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval,
    Finsupp.update_apply, acc, tag, c.one, c.three, keep, sign]

/-- The block certificate also exposes the test on the actual signed
word, without a bound on its magnitude or a positive-word premise. -/
theorem check_runs (c : Constants m) (acc : m 225 = a) (tag : m 234 = z) (ha : IsBit a) :
    ∃ w, Runs w checkText m 5 work (fun u =>
        Reports (u 225) (a = 1 ∧ IsTag z) ∧ u 229 = sign z ∧ u 228 = m 228) ∧
      PrefixIn checkText m 5 work ∧ SameOutside work m (evalBlock checkOps m) ∧
      Address.blockCharge checkOps m = checkCost a z := by
  obtain ⟨w, _, cert, pre, same⟩ := Export.certified check_fixed (check_writes m)
  refine ⟨w, cert.result ?_, pre, same, check_charge c acc tag⟩
  rintro _ _ rfl
  obtain ⟨val, rest⟩ := check_eval c acc tag
  exact ⟨val.symm ▸ keep_spec ha z, rest⟩

theorem run_check (pl : Layout P pc) (live : s.halted = false) (start : s.pc = pc+13)
    (low : 240 ≤ out) (c : Constants s.mem) (acc : s.mem 225 = a) (tag : s.mem 234 = z) :
    ∃ t, Export.Trip out P s t 5 (checkCost a z) work [] ∧
      t.pc = pc+18 ∧ t.mem 225 = keep a z ∧ t.mem 229 = sign z ∧ t.mem 228 = s.mem 228 := by
  obtain ⟨t, path, stop, mem⟩ :=
    Export.run_block check_fixed (check_writes _) live start pl.check out
  rw [check_charge c acc tag, check_touches low] at path
  exact ⟨t, path, stop, by rw [mem]; exact check_eval c acc tag⟩

theorem finish_charge (c : Constants m) (acc : m 225 = a) (last : m 229 = sign z) :
    Address.blockCharge finishOps m = finishCost a z := by
  simp [finishOps, Address.blockCharge, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.instruction,
    LinftySVP.Algorithm.Structured.Op.eval, instructionCost, FasterSVP.RAM.Instr.cost,
    Finsupp.update_apply, acc, last, c.one, c.two]
  rfl

theorem finish_touches (low : 240 ≤ out) (m : Memory) : Export.touches out finishOps m = [] := by
  simp [finishOps, Export.touches, Export.high, memoryAddresses, Named.Op.lower,
    LinftySVP.Algorithm.Structured.Op.instruction, show ¬ out ≤ 225 by omega,
    show ¬ out ≤ 229 by omega, show ¬ out ≤ 230 by omega, show ¬ out ≤ 231 by omega]

theorem finish_eval (c : Constants m) (acc : m 225 = a) (last : m 229 = sign z) :
    evalBlock finishOps m 225 = finish a z := by
  simp [finishOps, evalBlock, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval,
    Finsupp.update_apply, acc, last, c.one, c.two, finish]

theorem run_finish (pl : Layout P pc) (live : s.halted = false) (start : s.pc = pc+19)
    (low : 240 ≤ out) (c : Constants s.mem) (acc : s.mem 225 = a) (last : s.mem 229 = sign z) :
    ∃ t, Export.Trip out P s t 3 (finishCost a z) work [] ∧
      t.pc = pc+22 ∧ t.mem 225 = finish a z := by
  obtain ⟨t, path, stop, mem⟩ :=
    Export.run_block finish_fixed (finish_writes _) live start pl.finish out
  rw [finish_charge c acc last, finish_touches low] at path
  exact ⟨t, path, stop, by rw [mem]; exact finish_eval c acc last⟩

#print axioms check_runs

end CVPRelease.Tags
