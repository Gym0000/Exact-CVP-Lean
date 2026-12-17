import ExactCVP.ReleaseSetupLoops

/-! # Counted physical runs for binary length and powers of two -/

namespace CVPRelease.Setup

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

variable {W : Window} {m : Memory} {n : ℕ}

private theorem start_run {z : ℤ} (room : 256 < W.hi)
    (wide : bits z ≤ (W.env 0).width) (val : m 20 = (n : ℤ)) :
    Runs W (.atom (.const r[21] z)) m 1 loopWrites (fun u => u 20 = (n : ℤ) ∧ u 21 = z) := by
  apply Runs.atom
  · simp [Named.Op.lower]
  · simp [safeOp, Named.Op.lower, Op.instruction, operands, memoryAddresses, wide]
    omega
  · simp [Named.Op.lower, Op.writeAddress, loopWrites]
  · simp [Named.Op.lower, Op.eval, Finsupp.update_apply, val]

private def Halving (total j : ℕ) (s : Memory) : Prop :=
  ∃ x a : ℕ, s 20 = (x : ℤ) ∧ s 21 = (a : ℤ) ∧ x.size = j ∧ a + j = total

private theorem halve_loop (room : 256 < W.hi) (large : 2 ≤ (W.env 0).width)
    (wide : n.size ≤ (W.env 0).width) (val : m 20 = (n : ℤ)) (init : m 21 = 0) :
    Runs W (.whilePos r[20] (block halveOps)) m (n.size * (4 + 3) + 3) loopWrites
      (fun u => u 21 = (n.size : ℤ)) := by
  apply Runs.whilePos (I := Halving n.size) room (by decide)
    (show Halving n.size n.size m from ⟨n, 0, val, init, rfl, zero_add _⟩)
  · rintro j s ⟨x, a, vx, _, len, sum⟩
    change (0 < s 20 ↔ j ≠ 0) ∧ bits (s 20) ≤ _
    rw [vx, bits_nat, Int.natCast_pos, ← Nat.size_pos, len]
    omega
  · rintro j s ⟨x, a, vx, va, len, sum⟩
    have xpos : 0 < x := Nat.size_pos.mp (by omega)
    have step := halve_run room large (by omega : x.size ≤ (W.env 0).width)
      ((size_self a).trans (by omega)) vx va
    apply step.result
    rintro u _ ⟨ux, ua⟩
    refine ⟨x / 2, a + 1, ?_, ?_, ?_, by omega⟩
    · simpa [Finsupp.update_apply, show ctl = 256 from rfl] using ux
    · simpa [Finsupp.update_apply, show ctl = 256 from rfl] using ua
    · have := size_half xpos
      omega
  · rintro s ⟨x, a, _, va, _, sum⟩
    simp [Finsupp.update_apply, show ctl = 256 from rfl, va, ← sum]

/-- The input can be zero. The three exit instructions are still counted. -/
theorem size_run (room : 256 < W.hi) (large : 2 ≤ (W.env 0).width)
    (wide : n.size ≤ (W.env 0).width) (val : m 20 = (n : ℤ)) :
    Runs W sizeText m (1 + (n.size * 7 + 3)) loopWrites (fun u => u 21 = (n.size : ℤ)) :=
  (start_run (z := 0) room (Nat.zero_le _) val).seq_same fun _ _ h =>
    halve_loop room large wide h.1 h.2

private def Doubling (total j : ℕ) (s : Memory) : Prop :=
  j ≤ total ∧ s 20 = (j : ℤ) ∧ s 21 = ((2 ^ (total - j) : ℕ) : ℤ)

private theorem double_loop (room : 256 < W.hi) (large : 2 ≤ (W.env 0).width)
    (wide : n + 1 ≤ (W.env 0).width) (val : m 20 = (n : ℤ)) (init : m 21 = 1) :
    Runs W (.whilePos r[20] (block doubleOps)) m (n * (3 + 3) + 3) loopWrites
      (fun u => u 21 = ((2 ^ n : ℕ) : ℤ)) := by
  apply Runs.whilePos (I := Doubling n) room (by decide)
    (show Doubling n n m from ⟨le_rfl, val, by simp [init]⟩)
  · rintro j s ⟨le, vx, _⟩
    change (0 < s 20 ↔ j ≠ 0) ∧ bits (s 20) ≤ _
    rw [vx, bits_nat]
    exact ⟨by omega, (size_self j).trans (by omega)⟩
  · rintro j s ⟨le, vx, va⟩
    have scale : (2 ^ (n - (j + 1)) : ℕ).size ≤ (W.env 0).width := by
      rw [Nat.size_pow]
      omega
    apply (double_run room large ((size_self (j + 1)).trans (by omega)) scale vx va).result
    rintro u _ ⟨ux, ua⟩
    refine ⟨by omega, ?_, ?_⟩
    · simpa [Finsupp.update_apply, show ctl = 256 from rfl] using ux
    · rw [show n - j = n - (j + 1) + 1 by omega, pow_succ]
      simpa [Finsupp.update_apply, show ctl = 256 from rfl] using ua
  · rintro s ⟨_, _, va⟩
    simpa [Finsupp.update_apply, show ctl = 256 from rfl] using va

/-- Linear in the exponent, including the case of exponent zero. -/
theorem pow_run (room : 256 < W.hi) (large : 2 ≤ (W.env 0).width)
    (wide : n + 1 ≤ (W.env 0).width) (val : m 20 = (n : ℤ)) :
    Runs W powText m (1 + (n * 6 + 3)) loopWrites (fun u => u 21 = ((2 ^ n : ℕ) : ℤ)) :=
  (start_run (z := 1) room (show 1 ≤ (W.env 0).width by omega) val).seq_same fun _ _ h =>
    double_loop room large wide h.1 h.2

end CVPRelease.Setup
