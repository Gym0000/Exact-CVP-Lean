import ExactCVP.ReleaseOrientTestDispatch

/-!
# Boundary runs

These tests use the physical run contract. The quantified tests permit
arbitrary stale results and scratch. The placed tests exercise the caller's
jump on both outcomes, with real prefix and suffix instructions.
-/

namespace CVPRelease.OrientTest

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open CVP.Parameters (Schedule hot)

variable {c : Schedule} {n u v : ℕ} {m : Memory}

/-- Exact equality in the original scaled test gives a zero signed excess. -/
theorem tie_run (i : AtInput c n u v m) (edge : u * v * 2 ^ hot c n = 2 ^ n) :
    Runs (window c n u v) program m (ticks c n) writes (fun y =>
      Output c n u v m y ∧ y 210 = 1 ∧ y 211 = ((u * v : ℕ) : ℤ) ∧ y 27 = 0) := by
  have eq : u * v = threshold c n :=
    Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) (edge.trans (threshold_mul c n).symm)
  apply (run_any_size i).result
  intro y _ out
  exact ⟨out, out.sparse.mpr edge.le, by rw [out.power, eq], by rw [out.excess, eq, sub_self]⟩

/-- The first product above the boundary already returns zero. -/
theorem one_over_run (i : AtInput c n u v m) (edge : u * v = threshold c n + 1) :
    Runs (window c n u v) program m (ticks c n) writes (fun y =>
      Output c n u v m y ∧ y 210 = 0 ∧ y 27 = 1) := by
  apply (run_any_size i).result
  intro y _ out
  have diff : y 27 = 1 := by rw [out.excess, edge]; omega
  exact ⟨out, out.physical.2.2.2.mpr (by omega), diff⟩

/-- Either empty list gives a strictly negative signed difference. The length
of the other list has no upper bound. -/
theorem empty_run (i : AtInput c n u v m) (empty : u = 0 ∨ v = 0) :
    Runs (window c n u v) program m (ticks c n) writes (fun y =>
      Output c n u v m y ∧ y 210 = 1 ∧ y 27 = -y 211 ∧ y 27 < 0) := by
  have eq : u * v = 0 := Nat.mul_eq_zero.mpr empty
  apply (run_any_size i).result
  intro y _ out
  have pos : 0 < threshold c n := Nat.two_pow_pos _
  have diff : y 27 = -y 211 := by simp [out.excess, eq, out.power]
  have neg : y 27 < 0 := by rw [diff, out.power]; omega
  exact ⟨out, out.physical.2.2.1.mpr neg.le, diff, neg⟩

namespace Tests

/-- Concrete word expectations on the very memory returned by the text. -/
def Case (c : Schedule) (n u v : ℕ) (flag power limit excess : ℤ) : Prop :=
  ∀ m, AtInput c n u v m →
    Runs (window c n u v) program m (ticks c n) writes (fun y =>
      Output c n u v m y ∧ y 210 = flag ∧ y 211 = power ∧ y 212 = limit ∧ y 27 = excess)

private theorem check {flag power limit excess : ℤ}
    (a : ((decide (u * v ≤ threshold c n)).toNat : ℤ) = flag)
    (b : (threshold c n : ℤ) = power) (d : (Meter.limit c n : ℤ) = limit)
    (e : ((u * v : ℕ) : ℤ) - (threshold c n : ℤ) = excess) :
    Case c n u v flag power limit excess := by
  intro m i
  exact (run_any_size i).result (fun _ _ out =>
    ⟨out, out.bit.trans a, out.power.trans b, out.limit.trans d, out.excess.trans e⟩)

theorem rank_zero_tie : Case ⟨2, 100000⟩ 0 1 1 1 1 512 0 := by
  apply check <;> decide

theorem rank_zero_dense : Case ⟨2, 100000⟩ 0 1 2 0 1 512 1 := by
  apply check <;> decide

theorem both_empty : Case ⟨2, 100000⟩ 0 0 0 1 1 512 (-1) := by
  apply check <;> decide

/-- The quotient rounds down to three and the exponent is seven. -/
theorem nonexact_division : Case ⟨7, 3⟩ 10 8 16 1 128 65536 0 := by
  apply check <;> decide

theorem past_tie : Case ⟨7, 3⟩ 10 3 43 0 128 65536 1 := by
  apply check <;> decide

theorem before_tie : Case ⟨7, 3⟩ 10 1 127 1 128 65536 (-1) := by
  apply check <;> decide

/-- Positive rank can also have an empty countdown. -/
theorem unit_divisor : Case ⟨0, 1⟩ 513 2 1 0 1 512 1 := by
  apply check <;> decide

/-- The product needs more bits than either input. Its high bit is decisive. -/
theorem huge_product (i : AtInput ⟨2, 100000⟩ 20 (2^4096) (2^8192) m) :
    Runs (window ⟨2, 100000⟩ 20 (2^4096) (2^8192)) program m 117 writes (fun y =>
      y 210 = 0 ∧ y 211 = 1048576 ∧ y 212 = 536870912 ∧ y 27 = (2:ℤ)^12288 - 1048576) := by
  have prod : (2:ℕ)^4096 * 2^8192 = 2^12288 := by
    rw [← pow_add]
  have large : 2^20 < (2:ℕ)^12288 := by
    apply Nat.pow_lt_pow_right <;> decide
  apply (run_any_size i).result
  intro y _ out
  refine ⟨out.dense.mpr ?_, out.power, out.limit, ?_⟩
  · rw [prod, show hot ⟨2, 100000⟩ 20 = 0 by decide, pow_zero, mul_one]
    exact large
  · rw [out.excess, prod, Nat.cast_pow, Nat.cast_ofNat]
    rfl

/-- The first nonzero release quotient. Symbolic powers avoid expanding the
two enormous row counts or performing the search in a proof. -/
theorem huge_tie (i : AtInput ⟨2, 100000⟩ 100000 (2^50000) (2^49999) m) :
    Runs (window ⟨2, 100000⟩ 100000 (2^50000) (2^49999)) program m 500012 writes
      (fun y => y 210 = 1 ∧ y 211 = (2:ℤ)^99999 ∧ y 27 = 0) := by
  have eq : (2:ℕ)^50000 * 2^49999 * 2^hot ⟨2, 100000⟩ 100000 = 2^100000 := by
    rw [← pow_add, ← pow_add]
    exact congrArg (fun e : ℕ => (2:ℕ)^e)
      (show 50000 + 49999 + hot ⟨2, 100000⟩ 100000 = 100000 by decide)
  apply (tie_run i eq).result
  intro y _ out
  exact ⟨out.2.1, by rw [out.2.2.1, ← pow_add, Nat.cast_pow, Nat.cast_ofNat], out.2.2.2⟩

theorem empty_huge_left (i : AtInput ⟨2, 2^2048⟩ 4 (2^8192) 0 m) :
    Runs (window ⟨2, 2^2048⟩ 4 (2^8192) 0) program m (ticks ⟨2, 2^2048⟩ 4) writes
      (fun y => y 210 = 1 ∧ y 27 < 0) :=
  (empty_run i (Or.inr rfl)).result fun _ _ out => ⟨out.2.1, out.2.2.2⟩

theorem empty_huge_right (i : AtInput ⟨2, 3⟩ 4 0 (2^8192) m) :
    Runs (window ⟨2, 3⟩ 4 0 (2^8192)) program m (ticks ⟨2, 3⟩ 4) writes
      (fun y => y 210 = 1 ∧ y 27 < 0) :=
  (empty_run i (Or.inl rfl)).result fun _ _ out => ⟨out.2.1, out.2.2.2⟩

#print axioms rank_zero_tie
#print axioms rank_zero_dense
#print axioms both_empty
#print axioms nonexact_division
#print axioms past_tie
#print axioms before_tie
#print axioms unit_divisor
#print axioms huge_product
#print axioms huge_tie
#print axioms empty_huge_left
#print axioms empty_huge_right

end Tests
end CVPRelease.OrientTest
