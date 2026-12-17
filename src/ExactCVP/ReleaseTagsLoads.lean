import ExactCVP.ReleaseTagsCode

/-!
# Header and payload loads

The ordered trace filters at the output address. Every direct register
operand is smaller, so the trace sees precisely the indirect loads.
-/

namespace CVPRelease.Tags

open Guest LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm (Program Memory State bits addressBits instructionCost)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

variable {out pc n : ℕ} {s : State} {P : Program} {m u g : Memory} {a : ℤ}

structure Buffer (out n : ℕ) (g m : Memory) : Prop where
  low : 240 ≤ out
  dst : m 216 = (out : ℤ)
  payload : Export.Payload out n g m

structure Constants (m : Memory) : Prop where
  one : m 230 = 1
  two : m 231 = 2
  three : m 232 = 3

theorem Buffer.preserve (h : Buffer out n g m) {k : ℕ} (le : k ≤ n)
    (fr : SameOutside writes m u) : Buffer out k g u := by
  have low := h.low
  refine ⟨low, (fr _ (by simp [writes])).trans h.dst, ?_⟩
  intro i hi
  exact (fr _ (by rw [writes, Finset.mem_Icc]; omega)).trans (h.payload i (hi.trans_le le))

theorem Constants.preserve (h : Constants m) (fr : SameOutside work m u) : Constants u :=
  ⟨(fr 230 (by simp [work])).trans h.one, (fr 231 (by simp [work])).trans h.two,
    (fr 232 (by simp [work])).trans h.three⟩

def setupCost (out n : ℕ) (a : ℤ) : ℕ :=
  (17 + addressBits out + addressBits n) + (10 + (11 + (11 + (9 +
    ((25 + addressBits out + 2) + ((25 + addressBits n + 1) + (25 + bits a + 0)))))))

def fetchCost (out n : ℕ) (z : ℤ) : ℕ :=
  (25 + addressBits out + addressBits (n+1)) +
  ((17 + addressBits (out+(n+1)) + bits z) + (25 + addressBits (n+1) + 1))

theorem setup_charge (h : Buffer out n g m) (header : m out = (n : ℤ)) :
    Address.blockCharge setupOps m = setupCost out n (m 224) := by
  simp [setupOps, Address.blockCharge, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.instruction,
    LinftySVP.Algorithm.Structured.Op.eval, instructionCost, FasterSVP.RAM.Instr.cost,
    Finsupp.update_apply, h.dst, header]
  rfl

theorem setup_touches (h : Buffer out n g m) : Export.touches out setupOps m = [out] := by
  have low := h.low
  simp [setupOps, Export.touches, Export.high, memoryAddresses, Named.Op.lower,
    LinftySVP.Algorithm.Structured.Op.instruction, h.dst, show ¬ out ≤ 216 by omega,
    show ¬ out ≤ 224 by omega, show ¬ out ≤ 225 by omega, show ¬ out ≤ 226 by omega,
    show ¬ out ≤ 227 by omega, show ¬ out ≤ 228 by omega, show ¬ out ≤ 229 by omega,
    show ¬ out ≤ 230 by omega, show ¬ out ≤ 231 by omega, show ¬ out ≤ 232 by omega]

theorem setup_eval (h : Buffer out n g m) (header : m out = (n : ℤ)) :
    let u := evalBlock setupOps m
    Constants u ∧ u 228 = (n : ℤ) ∧ u 225 = m 224 ∧ u 229 = sign 0 ∧
      u 226 = ↑(out+2 : ℕ) ∧ u 227 = (n : ℤ) - 1 := by
  dsimp only
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;>
    simp [setupOps, evalBlock, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval,
      Finsupp.update_apply, h.dst, header, show sign 0 = 0 by decide]

theorem run_setup (pl : Layout P pc) (live : s.halted = false) (start : s.pc = pc)
    (h : Buffer out n g s.mem) (header : s.mem out = (n : ℤ)) :
    ∃ t, Export.Trip out P s t 8 (setupCost out n (s.mem 224)) writes [out] ∧
      t.pc = pc+8 ∧ Constants t.mem ∧ t.mem 228 = (n : ℤ) ∧ t.mem 225 = s.mem 224 ∧
      t.mem 229 = sign 0 ∧ t.mem 226 = ↑(out+2 : ℕ) ∧ t.mem 227 = (n : ℤ) - 1 := by
  obtain ⟨t, path, stop, mem⟩ :=
    Export.run_block setup_fixed (setup_writes _) live start pl.setup out
  rw [setup_charge h header, setup_touches h] at path
  exact ⟨t, path, stop, by rw [mem]; exact setup_eval h header⟩

theorem Buffer.last (h : Buffer out (n+1) g m) : m (out+(n+1)) = g (n+1) := by
  simpa only [Nat.add_assoc, Nat.add_comm 1 n] using h.payload n (Nat.lt_succ_self _)

theorem fetch_charge (h : Buffer out (n+1) g m) (c : Constants m) (len : m 228 = ↑(n+1 : ℕ)) :
    Address.blockCharge fetchOps m = fetchCost out n (g (n+1)) := by
  have low := h.low
  simp [fetchOps, Address.blockCharge, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.instruction,
    LinftySVP.Algorithm.Structured.Op.eval, instructionCost, FasterSVP.RAM.Instr.cost,
    Finsupp.update_apply]
  simp only [len, h.dst, c.one, show (out : ℤ) + ↑(n+1 : ℕ) = ↑(out+(n+1)) by omega,
    Int.toNat_natCast, ite_eq_right (show out+(n+1) ≠ 233 by omega), h.last]
  rfl

theorem fetch_touches (h : Buffer out (n+1) g m) (len : m 228 = ↑(n+1 : ℕ)) :
    Export.touches out fetchOps m = [out+(n+1)] := by
  have low := h.low
  simp [fetchOps, Export.touches, Export.high, memoryAddresses, Named.Op.lower,
    LinftySVP.Algorithm.Structured.Op.instruction, LinftySVP.Algorithm.Structured.Op.eval,
    Finsupp.update_apply, show ¬ out ≤ 216 by omega, show ¬ out ≤ 228 by omega,
    show ¬ out ≤ 230 by omega, show ¬ out ≤ 233 by omega, show ¬ out ≤ 234 by omega]
  simp only [len, h.dst, show (out : ℤ) + ↑(n+1 : ℕ) = ↑(out+(n+1)) by omega, Int.toNat_natCast]
  simp

theorem fetch_eval (h : Buffer out (n+1) g m) (c : Constants m) (len : m 228 = ↑(n+1 : ℕ)) :
    evalBlock fetchOps m 228 = ↑n ∧ evalBlock fetchOps m 234 = g (n+1) ∧
    evalBlock fetchOps m 225 = m 225 := by
  have low := h.low
  simp [fetchOps, evalBlock, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval,
    Finsupp.update_apply]
  simp only [len, h.dst, c.one, show (out : ℤ) + ↑(n+1 : ℕ) = ↑(out+(n+1)) by omega,
    Int.toNat_natCast, ite_eq_right (show out+(n+1) ≠ 233 by omega), h.last,
    show (↑(n+1 : ℕ) : ℤ) - 1 = ↑n by omega, and_self]

theorem run_fetch (pl : Layout P pc) (live : s.halted = false) (start : s.pc = pc+10)
    (h : Buffer out (n+1) g s.mem) (c : Constants s.mem) (len : s.mem 228 = ↑(n+1 : ℕ)) :
    ∃ t, Export.Trip out P s t 3 (fetchCost out n (g (n+1))) work [out+(n+1)] ∧
      t.pc = pc+13 ∧ t.mem 228 = ↑n ∧ t.mem 234 = g (n+1) ∧ t.mem 225 = s.mem 225 := by
  obtain ⟨t, path, stop, mem⟩ :=
    Export.run_block fetch_fixed (fetch_writes _) live start pl.fetch out
  rw [fetch_charge h c len, fetch_touches h len] at path
  exact ⟨t, path, stop, by rw [mem]; exact fetch_eval h c len⟩

end CVPRelease.Tags
