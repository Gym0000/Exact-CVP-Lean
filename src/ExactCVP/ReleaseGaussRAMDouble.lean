import ExactCVP.ReleaseGaussRAMBounds

/-!
# Constructing the power of two

The positive guard counts remaining doublings, independently of the
address range. The invariant records the number already performed. The
proof counts both the control write on every back edge and the one on
the exit transfer.
-/

namespace CVPRelease.GaussRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Series

def doubleWrites : Finset ℕ := {26, 203, 256}

theorem double_subset : doubleWrites ⊆ writes := by
  intro i hi
  simp only [doubleWrites, Finset.mem_insert, Finset.mem_singleton] at hi
  rw [mem_writes]
  omega

structure DoubleHead (i j : ℕ) (m : Memory) : Prop where
  one : m 25 = 1
  remaining : m 26 = (j : ℤ)
  power : m 203 = (2 : ℤ)^i

variable {W : Window} {m : Memory} {i j h : ℕ}

theorem DoubleHead.control (a : DoubleHead i j m) :
    DoubleHead i j (m.update ctl 1) := by
  change DoubleHead i j (m.update 256 1)
  constructor <;> simp [Finsupp.update_apply, a.one, a.remaining, a.power]

theorem double_step (room : ctl < W.hi) (wide : i + (j+1) + 1 ≤ (W.env 0).width)
    (a : DoubleHead i (j+1) m) :
    ExpLoop.Exact W (block doubleOps) m 2 doubleWrites (DoubleHead (i+1) j) := by
  have w1 : bits (1 : ℤ) ≤ (W.env 0).width := AtanLoop.literal_word room (n := 1) (by decide)
  have wc : bits ((j : ℤ)+1) ≤ (W.env 0).width := by
    simpa using (nat_bits (j+1)).trans (by omega : j+1 ≤ (W.env 0).width)
  have wp : bits ((2 : ℤ)^i) ≤ (W.env 0).width := (pow_bits i).trans_le (by omega)
  change 256 < W.hi at room
  apply ExpLoop.Exact.of_block doubleOps
  · simp [doubleOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, a.one, a.remaining, a.power, w1, wc, wp]
    omega
  · simp [doubleOps, writesIn, Named.Op.lower, Op.writeAddress, doubleWrites]
  · constructor <;> simp [doubleOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      a.one, a.remaining, a.power, pow_succ, mul_two]

/-- Exact charged run starting even in the middle of the loop. -/
theorem double_exact (room : ctl < W.hi) (wide : i+j+1 ≤ (W.env 0).width)
    (a : DoubleHead i j m) :
    ExpLoop.Exact W doubleText m (j*5 + 3) doubleWrites (DoubleHead (i+j) 0) := by
  have ctrl : ctl ∈ doubleWrites := by simp [doubleWrites, show ctl = 256 from rfl]
  induction j generalizing i m with
  | zero =>
    have off : ¬ 0 < m (26 : Fin 256).val := by
      change ¬ 0 < m 26
      rw [a.remaining]
      omega
    have word : bits (m (26 : Fin 256).val) ≤ (W.env 0).width := by
      change bits (m 26) ≤ _
      rw [a.remaining]
      exact Nat.zero_le _
    exact ⟨_, Steps.whileDone off room word, a.control,
      (SameOutside.refl doubleWrites m).update ctrl 1, prefixIn_whileDone off ctrl⟩
  | succ j ih =>
    have on : 0 < m (26 : Fin 256).val := by
      change 0 < m 26
      rw [a.remaining]
      omega
    have word : bits (m (26 : Fin 256).val) ≤ (W.env 0).width := by
      change bits (m 26) ≤ _
      rw [a.remaining]
      exact (nat_bits _).trans (by omega)
    obtain ⟨u, path, next, fr, pre⟩ := double_step room wide a
    obtain ⟨v, rest, out, fr', pre'⟩ := ih (i := i+1) (by omega) next.control
    rw [show (j+1)*5 + 3 = 1 + 2 + 2 + (j*5 + 3) by omega,
        show i + (j+1) = i+1+j by omega]
    exact ⟨v, Steps.whileMore on room word path rest, out, (fr.update ctrl 1).trans fr',
      prefixIn_whileMore on ctrl path pre pre'⟩

/-- Entry facts produced by the setup block. -/
structure Prepared (u v : ℤ) (h : ℕ) (m : Memory) : Prop where
  numerator : m 200 = u
  denominator : m 201 = v
  count : m 202 = (terms h : ℤ)
  start : DoubleHead 0 (h+1) m

theorem double_runs {u v : ℤ} (room : ctl < W.hi) (wide : h+2 ≤ (W.env 0).width)
    (a : Prepared u v h m) :
    Runs W doubleText m (doubleTicks h) writes (fun n => ExpLoop.Inputs n u v (terms h) h) := by
  have path := double_exact room (by omega : 0+(h+1)+1 ≤ (W.env 0).width) a.start
  apply path.runs.mono double_subset le_rfl
  intro n fr out
  refine ⟨(fr 200 (by simp [doubleWrites])).trans a.numerator,
    (fr 201 (by simp [doubleWrites])).trans a.denominator,
    (fr 202 (by simp [doubleWrites])).trans a.count, ?_⟩
  rw [ExpLoop.scale_eq]
  simpa only [Nat.zero_add] using out.power

end CVPRelease.GaussRAM
