import ExactCVP.ReleasePickLoopLayout

/-! # Computing the ceiling logarithm and its power of two -/

namespace CVPRelease.PickLoop

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open CVP.Parameters (ell)
open PickScan
open ExpLoop (Exact)

open LinftySVP.Algorithm (bits_add_bound bits_sub_bound)
variable {m n i j H : ℕ} {a : Fin m → Fraction} {d : Arrays} {p : Fraction}
  {W : Window} {u v : Memory} {xs : Fin m → ℚ} {s : ℚ}

structure Doubling (n i : ℕ) (u : Memory) : Prop where
  one : u 40 = 1
  zero : u 41 = 0
  target : u 42 = (n : ℤ)+n
  log : u 44 = (i : ℤ)
  dy : u 206 = ((2^i : ℕ) : ℤ)
  diff : u 43 = (n : ℤ)+n-((2^i : ℕ) : ℤ)

theorem Doubling.transfer (c : Doubling n i u) : Doubling n i (u.update ctl 1) := by
  constructor <;> simp [show ctl = 256 from rfl, Finsupp.update_apply, c.one, c.zero,
    c.target, c.log, c.dy, c.diff]

theorem twice_bits (n : ℕ) : bits ((n : ℤ)+n) ≤ n.size+1 :=
  bits_add_bound _ _ le_rfl le_rfl

theorem dy_bits (i : ℕ) : bits (((2^i : ℕ) : ℤ)) = i+1 := Nat.size_pow

theorem Doubling.test (l : Room W m n) (c : Doubling n i u) (hi : i ≤ ell n) :
    (0 < u 43 ↔ i < ell n) ∧ bits (u 43) ≤ (W.env 0).width := by
  rw [c.diff]
  constructor
  · rw [CVP.Parameters.ell, Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)]
    omega
  · have h := l.dy
    have h' := l.rank
    have t := twice_bits n
    have d := dy_bits i
    exact (bits_sub_bound _ _ (t.trans (show n.size+1 ≤ (W.env 0).width-1 by omega))
      (d.trans_le (by omega))).trans (by omega)

theorem begin_exact (l : Room W m n) (rank : u 205 = (n : ℤ)) :
    Exact W (block beginOps) u 6 writes (Doubling n 0) := by
  apply Exact.of_block beginOps
  · have top := l.top
    have wd : addressBits n + 2 ≤ (W.env 0).width := l.rank
    have := l.rank
    have twice := twice_bits n
    simp [beginOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, rank]
    omega
  · simp [beginOps, writesIn, Named.Op.lower, writeAddress, mem_writes]
  · constructor <;> simp [beginOps, evalBlock, Named.Op.lower, eval,
      Finsupp.update_apply, rank]

theorem double_exact (l : Room W m n) (c : Doubling n i u) (hi : i < ell n) :
    Exact W (block doubleOps) u 3 writes (Doubling n (i+1)) := by
  apply Exact.of_block doubleOps
  · have top := l.top
    have wd := l.rank
    have wide := l.dy
    have twice := twice_bits n
    have w : addressBits i ≤ i := Nat.size_le.mpr i.lt_two_pow_self
    have dy := (dy_bits i).le
    have sum := bits_add_bound _ _ dy dy
    simp at dy sum
    simp [doubleOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, c.one, c.dy, c.target, c.log]
    omega
  · simp [doubleOps, writesIn, Named.Op.lower, writeAddress, mem_writes]
  · constructor <;> simp [doubleOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      c.one, c.zero, c.target, c.log, c.dy, pow_succ, mul_two]

/-- The variant uses the mathematical logarithm only in the proof. The machine
branches on the signed difference 2n minus the current power. -/
theorem double_loop (l : Room W m n) (c : Doubling n i u) (total : i+j = ell n) :
    Exact W (.whilePos r[43] (block doubleOps)) u (6*j+3) writes (Rounded n) := by
  have ctrl : ctl ∈ writes := by decide
  induction j generalizing i u with
  | zero =>
    have eq : i = ell n := total
    subst i
    obtain ⟨test, wd⟩ := c.test l le_rfl
    have off : ¬0 < u 43 := fun h => (lt_irrefl _) (test.mp h)
    have t := c.transfer
    exact ⟨_, Steps.whileDone (r := r[43]) off l.top wd, ⟨t.one, t.zero, t.log, t.dy⟩,
      (SameOutside.refl _ _).update ctrl 1, prefixIn_whileDone off ctrl⟩
  | succ j ih =>
    have hi : i < ell n := by omega
    obtain ⟨test, wd⟩ := c.test l hi.le
    obtain ⟨v, step, next, fr, pre⟩ := double_exact l c hi
    obtain ⟨z, tail, out, frame, rest⟩ := ih next.transfer (by omega)
    rw [show 6*(j+1)+3 = 1+3+2+(6*j+3) by omega]
    exact ⟨z, Steps.whileMore (r := r[43]) (test.mpr hi) l.top wd step tail, out,
      (fr.update ctrl 1).trans frame, prefixIn_whileMore (test.mpr hi) ctrl step pre rest⟩

theorem rounding_exact (l : Room W m n) (rank : u 205 = (n : ℤ)) :
    Exact W rounding u (6+(6*ell n+3)) writes (Rounded n) :=
  (begin_exact l rank).seq (Finset.Subset.refl _) (Finset.Subset.refl _)
    (fun _ _ c => double_loop l c (Nat.zero_add _))

#print axioms rounding
#print axioms rounding_exact

end CVPRelease.PickLoop
