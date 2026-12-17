import ExactCVP.ReleaseAddressLibrary

/-!
# Exact additional charge of the supplied journal writer

This continuation result is separate from the relocation costs. The
journal length enters the estimate only if the caller runs the writer.
-/

namespace CVPRelease.Address

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib.Compose
open CVPRelease.Guest

/-- Charge the actual operands in the successive memories of a block. -/
noncomputable def blockCharge : Ops → Memory → ℕ
  | [], _ => 0
  | op :: ops, m =>
    let o := op.lower bank 0
    instructionCost m o.instruction + blockCharge ops (o.eval m false)

theorem op_step {P : Program} {s : State} (op : Op)
    (live : s.halted = false) (fetch : P[s.pc]? = some op.instruction)
    (det : ∀ r, op ≠ .fairBit r) :
    step P s = PMF.pure (s.advance (instructionCost s.mem op.instruction) (s.pc + 1)
      (op.eval s.mem false) false) := by
  rw [step_deterministic P s op.instruction live fetch
    (by cases op <;> simp [Op.instruction]) (by cases op <;> simp_all [Op.instruction])]
  cases op <;> first | rfl | exact (det _ rfl).elim

theorem block_time {P : Program} {w : Window} {s z : State} (ops : Ops)
    (safe : safeBlock w ops s.mem) (live : s.halted = false)
    (placed : At P s.pc (fragment ctl (lowered (block ops)) s.pc))
    (path : run P ops.length s = PMF.pure z) :
    z.time = s.time + blockCharge ops s.mem := by
  induction ops generalizing s with
  | nil =>
    have hz : z ∈ (run P 0 s).support := by
      rw [show run P 0 s = PMF.pure z from path, PMF.mem_support_pure_iff]
    obtain rfl : z = s := (PMF.mem_support_pure_iff _ _).mp hz
    rfl
  | cons op ops ih =>
    let o := op.lower bank 0
    let t := s.advance (instructionCost s.mem o.instruction) (s.pc + 1)
      (o.eval s.mem false) false
    have first : P[s.pc]? = some o.instruction := placed.first 0 (by
      change 0 < 1
      decide)
    have hs : step P s = PMF.pure t := op_step o live first safe.1
    rw [List.length_cons, Nat.add_comm _ 1, run_add, run_one, hs, PMF.pure_bind] at path
    have tail := ih (s := t) safe.2.2 rfl placed.second path
    rw [tail]
    exact Nat.add_assoc _ _ _

/-- Exact writer cost, in the order of the two stores and four additions. -/
def writerCost (F n a : ℕ) (v : ℤ) : ℕ :=
  (17 + addressBits (data F a) + bits v) +
  ((25 + addressBits n + addressBits n) +
  ((25 + addressBits (2 * n) + addressBits F) +
  ((25 + addressBits (data F n) + 1) +
  ((17 + addressBits (slot F n) + addressBits (data F a)) +
   (25 + addressBits n + 1)))))

theorem slot_bits (F n : ℕ) : addressBits (slot F n) ≤ addressBits F + addressBits n + 3 := by
  change addressBits (data F n + 1) ≤ _
  rw [← cast_bits, Nat.cast_add]
  exact bits_add_bound _ _ (L := addressBits F + addressBits n + 2)
    (data_bits F n) (by change 1 ≤ addressBits F + addressBits n + 2; omega)

theorem writerCost_le (F n a : ℕ) (v : ℤ) :
    writerCost F n a v ≤ 146 + 5 * addressBits F + 6 * addressBits n +
      2 * addressBits a + bits v := by
  unfold writerCost
  have := data_bits F a
  have := data_bits F n
  have := double_bits n
  have := slot_bits F n
  omega

theorem writer_charge {F a n : ℕ} {u : Memory} {v : ℤ}
    (hf : 257 ≤ F) (reg : Regs F n u) (dst : u 223 = data F a) (val : u 224 = v) :
    blockCharge writerOps u = writerCost F n a v := by
  have d0 : 220 ≠ data F a := by unfold data; omega
  have d1 : 221 ≠ data F a := by unfold data; omega
  have d2 : 222 ≠ data F a := by unfold data; omega
  have d3 : 223 ≠ data F a := by unfold data; omega
  have j1 : 221 ≠ slot F n := by unfold slot; omega
  have j2 : 222 ≠ slot F n := by unfold slot; omega
  have dbl : (n : ℤ) + n = ↑(2 * n : ℕ) := by omega
  have sum : (↑(2 * n : ℕ) : ℤ) + F = ↑(data F n) := by unfold data; omega
  have addr : (data F n : ℤ) + 1 = (slot F n : ℤ) := by unfold data slot; omega
  simp [writerOps, blockCharge, Named.Op.lower, Op.instruction, Op.eval, Finsupp.update_apply,
    instructionCost, FasterSVP.RAM.Instr.cost]
  simp only [dst, val, reg.1, reg.2.1, reg.2.2, Int.toNat_natCast, ite_eq_right d0,
    ite_eq_right d1, ite_eq_right d2, ite_eq_right d3, dbl, sum, addr,
    ite_eq_right j1, ite_eq_right j2]
  rfl

end CVPRelease.Address
