import ExactCVP.ReleasePickLoopRounding

/-! # The multiplier, count and initial search state -/

namespace CVPRelease.PickLoop

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open CVP.Parameters (ell)
open PickScan
open ExpLoop (Exact)

open LinftySVP.Random (bits_mul_le)
variable {m n i j H : ℕ} {a : Fin m → Fraction} {d : Arrays} {p : Fraction}
  {W : Window} {u v : Memory} {xs : Fin m → ℚ} {s : ℚ}

theorem multiplier_eq (n : ℕ) :
    let x := fourth n * fourth n
    x*x*x = (power n 1 : ℤ) := by
  dsimp only
  rw [eighth_eq, ← Nat.cast_mul, ← Nat.cast_mul]
  change ((Pick.N n ^ 8 * Pick.N n ^ 8 * Pick.N n ^ 8 : ℕ) : ℤ) = _
  rw [← pow_add, ← pow_add]
  rfl

theorem multiplier_exact (l : Room W m n) (c : Rounded n u) :
    Exact W (block multiplierOps) u 5 writes
      (fun v => Rounded n v ∧ v 48 = (power n 1 : ℤ)) := by
  apply Exact.of_block multiplierOps
  · have top := l.top
    have wd := l.dy
    have hN : bits (Pick.N n : ℤ) ≤ ell n+1 := (dy_bits (ell n)).le
    obtain ⟨h2, h4, h8⟩ := powers_fit hN
    have h16 := bits_mul_le (fourth n * fourth n) (fourth n * fourth n)
    dsimp only [fourth] at h4 h8 h16
    simp at hN
    simp [multiplierOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, c.dy]
    omega
  · simp [multiplierOps, writesIn, Named.Op.lower, writeAddress, mem_writes]
  · refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    all_goals simp [multiplierOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      c.one, c.zero, c.log, c.dy]
    exact multiplier_eq n

theorem seed_exact (l : Room W m n) (len : u 204 = (m : ℤ))
    (c : Rounded n u) (fac : u 48 = (power n 1 : ℤ)) :
    Exact W (block seedOps) u 6 writes (Head xs s n 0 (Pick.count n)) := by
  apply Exact.of_block seedOps
  · have top := l.top
    have wd := l.dy
    have length := CenterRAM.addrWord (Nat.le_of_succ_le l.len)
    have e : bits (ell n : ℤ) ≤ ell n := Nat.size_le.mpr (ell n).lt_two_pow_self
    have square := bits_mul_le (ell n : ℤ) (ell n : ℤ)
    have cube := bits_mul_le ((ell n : ℤ)*(ell n : ℤ)) (ell n : ℤ)
    simp at e square cube
    simp [seedOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, c.log, c.one, c.zero, len]
    omega
  · simp [seedOps, writesIn, Named.Op.lower, writeAddress, mem_writes]
  · refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, Nat.zero_add _, ?_, ?_, ?_, ?_, ?_⟩,
      ⟨?_, fun pos => (lt_irrefl _ pos).elim⟩⟩
    all_goals simp [seedOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      c.one, c.zero, c.log, c.dy, fac, len, Pick.count_eq, pow_succ, bestGap, power,
      Nat.pow_eq]

/-- Every setup instruction is charged, including the unsuccessful guard. -/
def setupSteps (n : ℕ) := 6+(6*ell n+3)+(5+6)

theorem prepare_exact (l : Room W m n) (src : Source a d p n u) (sep : Apart d m writes) :
    Exact W prepare u (setupSteps n) writes (Head xs s n 0 (Pick.count n)) := by
  apply (rounding_exact l src.rank).seq (Finset.Subset.refl _) (Finset.Subset.refl _)
  intro v f c
  apply (multiplier_exact l c).seq (Finset.Subset.refl _) (Finset.Subset.refl _)
  rintro w g ⟨r, fac⟩
  exact seed_exact l (src.frame sep (f.trans g)).len r fac

theorem next_exact (l : Room W m n) (hn : 0 < n) (c : Control n i (j+1) u) :
    Exact W (block nextOps) u 3 nextWrites (Control n (i+1) j) := by
  have count := c.total
  apply Exact.of_block nextOps
  · have top := l.top
    have idx : addressBits i ≤ (W.env 0).width := l.counter (by omega)
    have rem : bits ((j : ℤ)+1) ≤ (W.env 0).width := by
      rw [← Nat.cast_succ]
      exact l.counter (i := j+1) (by omega)
    have r : addressBits (power n i) ≤ (W.env 0).width := l.pow i (by omega)
    have step : addressBits (power n 1) ≤ (W.env 0).width := l.pow 1 (Pick.count_pos hn)
    have wd := l.dy
    simp [nextOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, c.index, c.left, c.one, c.pow, c.factor]
    omega
  · simp [nextOps, writesIn, Named.Op.lower, writeAddress, nextWrites]
  · refine ⟨⟨?_, ?_, ?_, ?_⟩, by omega, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp [nextOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      c.one, c.zero, c.log, c.dy, c.count, c.left, c.index, c.factor, c.pow, power_next n i]

#print axioms prepare
#print axioms nextOps
#print axioms prepare_exact
#print axioms next_exact

end CVPRelease.PickLoop
