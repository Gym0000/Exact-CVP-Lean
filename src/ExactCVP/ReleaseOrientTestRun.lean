import ExactCVP.ReleaseOrientTestText

/-!
# Paid execution on arbitrary incoming memory

The denominator is read from cell 202. Neither the product nor the power is
an input, and no comparison uses truncated natural subtraction.
-/

namespace CVPRelease.OrientTest

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Parameters (Schedule hot)
open BudgetGate (Room Word PowState limitInit scratch)

variable {c : Schedule} {n u v : ℕ} {m : Memory} {w : Window}

theorem width_q (c : Schedule) (u v : ℕ) : c.q < 2 ^ dataWidth c u v :=
  Nat.size_le.mp (le_max_left ..)

theorem width_left (c : Schedule) (u v : ℕ) : u < 2 ^ dataWidth c u v :=
  Nat.size_le.mp ((Nat.le_add_right ..).trans (le_max_right ..))

theorem width_right (c : Schedule) (u v : ℕ) : v < 2 ^ dataWidth c u v :=
  Nat.size_le.mp ((Nat.le_add_left ..).trans (le_max_right ..))

theorem width_product (c : Schedule) (u v : ℕ) : u * v < 2 ^ dataWidth c u v := by
  have a : u < 2 ^ Nat.size u := Nat.size_le.mp le_rfl
  have b : v < 2 ^ Nat.size v := Nat.size_le.mp le_rfl
  calc
    u * v < 2 ^ Nat.size u * 2 ^ Nat.size v := Nat.mul_lt_mul_of_lt_of_lt a b
    _ = 2 ^ (Nat.size u + Nat.size v) := (pow_add ..).symm
    _ ≤ 2 ^ dataWidth c u v := Nat.pow_le_pow_right (by decide) (le_max_right ..)

theorem power_word (r : Room w n (dataWidth c u v)) :
    Word w (threshold c n) :=
  r.pow ((exponent_le c n).trans (by omega))

/-- Certification of the four actual initialization instructions against
the five-word interface. The divisor is positive even for rank zero. -/
theorem init_run (r : Room w n (dataWidth c u v)) (i : AtInput c n u v m) :
    Runs w (block limitInit) m 4 scratch (PowState (exponent c n) (exponent c n)) := by
  have hi := r.bank
  have le : n / c.q ≤ n := Nat.div_le_self ..
  have div : m 200 / m 202 = ((n / c.q : ℕ) : ℤ) := by
    rw [i.rank, i.q, Int.natCast_ediv]
  have wd : bits (m 200 / m 202) ≤ (w.env 0).width := by
    rw [div]
    exact r.rank.mono le
  have wn : bits (m 200) ≤ (w.env 0).width := i.rank ▸ r.rank
  have wq : bits (m 202) ≤ (w.env 0).width := i.q ▸ r.data (width_q c u v)
  have one : bits (1 : ℤ) ≤ (w.env 0).width := r.small (x := 1) (by decide)
  apply Runs.block
  · simp [limitInit, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, wd, wn, wq, one]
    omega
  · simp [limitInit, writesIn, Named.Op.lower, Op.writeAddress, scratch]
  · refine ⟨le_rfl, ?_, ?_, ?_⟩ <;>
      simp [limitInit, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
        i.rank, i.q, exponent, hot, Nat.cast_sub le, Int.natCast_ediv]

/-- Both factors, their product, and the power used for subtraction fit
the operand envelope. The old value at each destination is irrelevant. -/
theorem compare_run (r : Room w n (dataWidth c u v)) (i : AtInput c n u v m)
    (acc : m 22 = (threshold c n : ℤ)) :
    Runs w (block compareOps) m 6 writes (fun y =>
      y 211 = (threshold c n : ℤ) ∧ y 212 = (Meter.limit c n : ℤ) ∧
      y 27 = ((u * v : ℕ) : ℤ) - (threshold c n : ℤ)) := by
  have hi := r.bank
  have wu : bits (m 203) ≤ (w.env 0).width := i.left ▸ r.data (width_left c u v)
  have wv : bits (m 204) ≤ (w.env 0).width := i.right ▸ r.data (width_right c u v)
  have wp : bits (m 203 * m 204) ≤ (w.env 0).width := by
    rw [i.left, i.right, ← Nat.cast_mul]
    exact r.data (width_product c u v)
  have wt : bits (m 22) ≤ (w.env 0).width := acc ▸ power_word r
  have zero : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have factor : bits (512 : ℤ) ≤ (w.env 0).width := r.small (x := 512) le_rfl
  have cap : Meter.limit c n = 512 * threshold c n := rfl
  apply Runs.block
  · simp [compareOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, wu, wv, wp, wt, zero, factor]
    omega
  · simp [compareOps, writesIn, Named.Op.lower, Op.writeAddress, writes, scratch]
  · simp [compareOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      acc, cap, i.left, i.right]

/-- Four initialization steps, five per doubling and three on loop exit,
six arithmetic instructions, and at most four for control and the bit. -/
def ticks (c : Schedule) (n : ℕ) : ℕ := 5 * exponent c n + 17

theorem ticks_le (c : Schedule) (n : ℕ) : ticks c n ≤ 5 * n + 17 := by
  unfold ticks
  have := exponent_le c n
  omega

/-- The output, frame and physical write prefix all belong to the same run. -/
theorem program_run (r : Room w n (dataWidth c u v)) (i : AtInput c n u v m) :
    Runs w program m (ticks c n) writes (Output c n u v m) := by
  have sub : scratch ⊆ writes := Finset.subset_union_left
  rw [show ticks c n = 4 + (exponent c n * 5 + 3 + (6 + 4)) by unfold ticks; omega]
  apply (BudgetGate.enlarge (init_run r i) sub).seq_same
  intro a fa init
  apply (BudgetGate.enlarge (BudgetGate.power_run r (exponent_le c n) init) sub).seq_same
  intro b fb pow
  have first := fa.trans fb
  apply (compare_run r (i.frame first) pow).seq_same
  intro x fx vals
  have diff := (r.data (width_product c u v)).diff (power_word r)
  have bit := BudgetGate.nonpos_run r[210] (E := {210, 256}) r.bank
    (by simp [show ctl = 256 from rfl]) (by simp) vals.2.2 diff
  have last : ({210, 256} : Finset ℕ) ⊆ writes := by
    simp [Finset.insert_subset_iff, writes, scratch]
  apply bit.mono last le_rfl
  intro y fy flag
  have fr := (first.trans fx).trans (fy.mono last)
  exact ⟨i.frame fr, flag, (fy _ (by simp)).trans vals.1,
    (fy _ (by simp)).trans vals.2.1, (fy _ (by simp)).trans vals.2.2, fr⟩

/-- A concrete sufficient window with no workspace above the bank. -/
def window (c : Schedule) (n u v : ℕ) : Window :=
  BudgetGate.localWindow n (dataWidth c u v) 257

theorem run_any_size (i : AtInput c n u v m) :
    Runs (window c n u v) program m (ticks c n) writes (Output c n u v m) :=
  program_run ⟨Nat.lt_succ_self 256, le_rfl⟩ i

#print axioms width_product
#print axioms init_run
#print axioms compare_run
#print axioms program_run
#print axioms run_any_size

end CVPRelease.OrientTest
