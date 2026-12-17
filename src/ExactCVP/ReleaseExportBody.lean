import ExactCVP.ReleaseExportCode

/-!
# One physical copy

At counter n+1 the load is from the data lane at F+2*(n+1). Its value
is charged once by the load and once by the store, with no width premise.
-/

namespace CVPRelease.Export

open Guest
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

variable {F out n cap pc : ℕ} {g m : Memory} {xs : List ℕ} {P : Program} {s : State}

def bodyWrites (out n : ℕ) : Finset ℕ := insert (out+(n+1)) work

def bodyCost (F out n : ℕ) (v : ℤ) : ℕ :=
  (25 + addressBits (n+1) + addressBits (n+1)) +
  ((25 + addressBits F + addressBits (2*(n+1))) +
  ((17 + addressBits (data F (n+1)) + bits v) +
  ((25 + addressBits out + addressBits (n+1)) +
  ((25 + addressBits (n+1) + 1) + (17 + addressBits (out+(n+1)) + bits v)))))

private theorem arith (F out n : ℕ) :
    (↑(n+1 : ℕ) : ℤ) + ↑(n+1 : ℕ) = ↑(2*(n+1) : ℕ) ∧
    (F : ℤ) + ↑(2*(n+1) : ℕ) = ↑(data F (n+1)) ∧
    (out : ℤ) + ↑(n+1 : ℕ) = ↑(out+(n+1)) ∧
    (↑(n+1 : ℕ) : ℤ) - 1 = ↑n := by
  unfold data
  omega

theorem body_writes (h : Input F out cap g xs m) (count : m 223 = ↑(n+1 : ℕ)) :
    writesIn (bodyWrites out n) bodyOps m := by
  simp [bodyOps, writesIn, Named.Op.lower, Op.writeAddress, Op.eval, Finsupp.update_apply,
    bodyWrites, work, h.dst, count]
  omega

theorem body_eval (h : Input F out cap g xs m) (count : m 223 = ↑(n+1 : ℕ)) :
    evalBlock bodyOps m 223 = ↑n ∧ evalBlock bodyOps m (out+(n+1)) = g (n+1) := by
  obtain ⟨dbl, src, dst, dec⟩ := arith F out n
  have hd : 257 ≤ data F (n+1) := h.base.trans (Heap.le_data ..)
  have low := h.low
  simp [bodyOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply]
  simp only [count, h.dst, h.regs.1, h.regs.2.2, dbl, src, dst, dec, Int.toNat_natCast,
    ite_eq_right (show data F (n+1) ≠ 225 by omega), h.image.values,
    ite_eq_right (show 223 ≠ out + (n+1) by omega), ite_true, and_self]

theorem body_charge (h : Input F out cap g xs m) (count : m 223 = ↑(n+1 : ℕ)) :
    Address.blockCharge bodyOps m = bodyCost F out n (g (n+1)) := by
  obtain ⟨dbl, src, dst, _⟩ := arith F out n
  have hd : 257 ≤ data F (n+1) := h.base.trans (Heap.le_data ..)
  simp [bodyOps, Address.blockCharge, Named.Op.lower, Op.instruction, Op.eval,
    instructionCost, FasterSVP.RAM.Instr.cost, Finsupp.update_apply]
  simp only [count, h.dst, h.regs.1, h.regs.2.2, dbl, src, dst, Int.toNat_natCast,
    ite_eq_right (show data F (n+1) ≠ 225 by omega), h.image.values]
  rfl

theorem body_touches (h : Input F out cap g xs m) (count : m 223 = ↑(n+1 : ℕ))
    (le : n+1 ≤ cap) :
    touches F bodyOps m = [data F (n+1)] := by
  obtain ⟨dbl, src, dst, _⟩ := arith F out n
  have hf := h.base
  have room := h.room
  simp [bodyOps, touches, high, memoryAddresses, Named.Op.lower, Op.instruction, Op.eval,
    Finsupp.update_apply, show ¬ F ≤ 216 by omega, show ¬ F ≤ 220 by omega,
    show ¬ F ≤ 222 by omega, show ¬ F ≤ 223 by omega, show ¬ F ≤ 225 by omega,
    show ¬ F ≤ 226 by omega, show ¬ F ≤ 227 by omega]
  simp only [count, h.dst, h.regs.1, dbl, src, dst, Int.toNat_natCast]
  simp [Heap.le_data, show ¬ F ≤ out + (n+1) by omega]

/-- The named block returns the raw signed integer, including a sparse zero. -/
theorem body_runs (h : Input F out cap g xs m) (count : m 223 = ↑(n+1 : ℕ)) :
    ∃ w, Runs w bodyText m 6 (bodyWrites out n)
      (fun u => u 223 = ↑n ∧ u (out+(n+1)) = g (n+1)) ∧
      PrefixIn bodyText m 6 (bodyWrites out n) ∧
      SameOutside (bodyWrites out n) m (evalBlock bodyOps m) := by
  obtain ⟨w, _, run, pre, fr⟩ := certified body_fixed (body_writes h count)
  exact ⟨w, run.result (fun _ _ eq => eq.symm ▸ body_eval h count), pre, fr⟩

theorem run_body (pl : Layout P pc) (live : s.halted = false) (start : s.pc = pc+12)
    (h : Input F out cap g xs s.mem) (count : s.mem 223 = ↑(n+1 : ℕ)) (le : n+1 ≤ cap) :
    ∃ t, Trip F P s t 6 (bodyCost F out n (g (n+1))) (bodyWrites out n) [data F (n+1)] ∧
      t.pc = pc+18 ∧ t.mem 223 = ↑n ∧ t.mem (out+(n+1)) = g (n+1) := by
  obtain ⟨t, path, back, tm⟩ :=
    run_block body_fixed (body_writes h count) live start pl.body F
  rw [body_charge h count, body_touches h count le] at path
  exact ⟨t, path, back, by rw [tm]; exact body_eval h count⟩

end CVPRelease.Export
