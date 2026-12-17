import ExactCVP.ReleaseCyclePriceBlock
import ExactCVP.ReleaseCyclePricePhysical

/-!
# Boundary cases for the closed price

The exact counter tests evaluate budgets. They make no claim that a
guest with an arbitrarily small time allowance solves the decision problem.
-/

namespace CVPRelease.CyclePrice.Boundary

open LinftySVP.Algorithm CVP.Checks.AVW.Minimum
open VoteEnter (capacity guestCharge)

/-- No visit is charged at height zero. The head test, initialization
and physical leaf are still present for every time function. -/
theorem zero_height (T : ℕ → ℕ) :
    let cost := Cycle.cap [] 0 1 0 258 274 873 T
    cost.ticks = 311 ∧ cost.time = 224662 := by
  rw [cap_eq]
  simp only [Nat.mul_zero, Nat.zero_mul, Nat.zero_add]
  decide

/-- Every installed word has a twelve-bit physical destination. The
additional bit per entry is part of the cleanup potential. -/
theorem journal : Guest.logBits 2048 (List.range 599) = 7787 := by
  rw [← Clear.physicalBits_logBits, List.length_range, Clear.physicalBits]
  calc
    _ = ∑ _i ∈ Finset.range 599, 13 := by
      apply Finset.sum_congr rfl
      intro i hi
      have lt := Finset.mem_range.mp hi
      have index : (List.range 599)[i]? = some i := by
        rw [List.getElem?_eq_getElem (by simpa only [List.length_range] using lt), List.getElem_range]
      rw [Clear.dest, index, Option.getD_some]
      change (2048 + 2*i).size + 1 = 13
      have lo := Nat.lt_size.mpr (show 2^11 ≤ 2048 + 2*i by omega)
      have up := Nat.size_le.mpr (show 2048 + 2*i < 2^12 by omega)
      omega
    _ = _ := by simp

/-- A single isolated spike in the solver allowance. -/
def spike (P : ℕ) : ℕ := if P = 2 then 1 else 0

theorem spike_rate (P : ℕ) (_ : 2 ≤ P) :
    (spike P : ℝ) ≤ (2 : ℕ) * (P : ℝ) ^ (3 - (4 : ℝ)) := by
  by_cases e : P = 2
  · subst P
    norm_num [spike]
  · rw [show spike P = 0 from ite_eq_right e, Nat.cast_zero]
    positivity

theorem guest_time :
    (guestCharge [.halt] spike (Signed.precision 1) 2048 1449 4297 2).time = 2175611390 := by
  simp only [guestCharge, Repeat.time, BoolCall.time, Verdict.allowance, Invoke.allowance,
    List.length_range, show capacity 2 - 1 + 1 = 599 by decide, journal]
  decide

/-- The PC crosses 4096 inside the initializer. The wire ends at the
bank. All 28 nodes use 208 trials, with the final dispatch paid once. -/
theorem relocated_counters :
    let cost := Cycle.cap [.halt] 4095 1 1 258 1449 2048 spike
    Cycle.votePC (4095+82) = 4297 ∧ Cycle.finishPC (4095+82) 1 = 4427 ∧
    1449 + capacity 2 = 2048 ∧ spike 3 < spike 2 ∧
    cost.ticks = 77335103 ∧ cost.time = 73382599336 := by
  rw [cap_eq]
  simp only [show padSize 1 1 = 2 by decide, show Cycle.votePC (4095+82) = 4297 by decide,
    guest_time]
  decide

/-- At rank zero the original side is one. The weakened exponent is
two and the guest exponent is negative. All parameters of the integer
charge are supplied before evaluating either counter. -/
theorem rank_zero :
    let b := blockCharge 2 0 0 12 12 1 1
    let cost := Cycle.cap [.halt] 4095 1 1 258 1449 2048 spike
    cost.ticks ≤ b ∧ cost.time ≤ b := by
  have room : VoteEnter.Layout 1 (padSize 1 1) 258 1436 1449 2048 :=
    ⟨le_rfl, by decide, by decide, by decide⟩
  exact blockCharge_fits (K := 2) (w := 0) (n := 0) (f := 12) (c := 12) (d := 1)
    (pc := 4095) [.halt] spike_rate one_pos (by norm_num) (by decide) (by decide) (by decide) room

/-- Height can attain the bound and determine the padding. The layout
is tight at every boundary, while the program may be placed anywhere. -/
theorem height_limit (Z : Program) (pc : ℕ) :
    let T := fun P : ℕ => if P = 8 then 1 else 0
    let cost := Cycle.cap Z pc 1 5 258 454 17825 T
    let C := coefficient 8 1 1 (addressBits 17825) (addressBits pc) Z.length
    padSize 1 5 = 8 ∧ T 9 < T 8 ∧ 454 + capacity 8 = 17825 ∧
    (cost.time : ℝ) ≤ C ∧ (cost.ticks : ℝ) ≤ C := by
  intro T cost C
  have rate (P : ℕ) (_ : 2 ≤ P) : (T P : ℝ) ≤ (8 : ℕ) * (P : ℝ) ^ (3 - (4 : ℝ)) := by
    by_cases e : P = 8
    · subst P
      norm_num [T]
    · rw [show T P = 0 from ite_eq_right e, Nat.cast_zero]
      positivity
  have room : VoteEnter.Layout 1 (padSize 1 5) 258 261 454 17825 :=
    ⟨le_rfl, le_rfl, by decide, by decide⟩
  have both := padded_rate (K := 8) (w := 1) (θ := 1) Z pc rate one_pos
    (by norm_num) one_pos (by decide) room
  refine ⟨by decide, by decide, by decide, ?_⟩
  simp only [Nat.cast_one, Real.one_rpow, mul_one] at both
  exact both

/-- Only the time at side two is constrained, even for a vanishing
solver constant. The price still covers all non-guest work. -/
theorem local_zero (Z : Program) (T : ℕ → ℕ) (ht : T 2 = 0) :
    let cost := Cycle.cap Z 0 1 1 258 274 873 T
    let C := factor 0 0 1 873 0 Z.length
    (cost.time : ℝ) ≤ C ∧ (cost.ticks : ℝ) ≤ C := by
  have room : VoteEnter.Layout 1 (padSize 1 1) 258 261 274 873 :=
    ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  have both := padded_rate_at (T := T) (K := 0) (w := 0) (δ := 1) (θ := 1) Z 0
    (by rw [show padSize 1 1 = 2 by decide, ht, Nat.cast_zero, zero_mul])
    one_pos (by norm_num) one_pos (by decide) room
  rw [factor_eq]
  simp only [Nat.cast_one, Real.one_rpow, mul_one] at both
  exact both

/-- Quotient rounding at consecutive block dimensions. The first
exponent rounds 7.5 up to 8 and the second is exactly 10. -/
theorem rounding (K w f c len : ℕ) :
    blockCharge K w 39 f c len 2 = coefficient K w 4 f c len * 256 ∧
    blockCharge K w 40 f c len 2 = coefficient K w 5 f c len * 1024 :=
  ⟨rfl, rfl⟩

open CVP.Checks.AVW.HighBits CVPRelease.Flow
open WalkInit.Boundary (A B C height_one)

/-- A signed singleton, with one arbitrary integer in every unused
low register, the initial tape and the future wire. -/
def word (old : ℤ) (i : ℕ) : ℤ :=
  if i = 200 then 261 else if i = 204 then 274 else
  if i = 210 then 1 else if i = 211 then 2 else
  if i = 212 then 258 else if i = 213 then 261 else
  if i = 214 then 16 else if i = 220 then 873 else
  if i = 240 then 1 else if 258 ≤ i ∧ i < 261 then 0 else old

/-- The 14 tape cells at 261 through 274 fill the future fields and
the header. The ABI only requires separation from the source tables. -/
theorem tight_input (old : ℤ) :
    ∃ m : Memory, WalkInit.Input m (encode A B C) 258 261 261 274 873 ∧
      m 20 = old ∧ m 215 = old ∧ m 250 = old ∧ m 261 = old ∧ m 274 = old ∧ m 872 = old := by
  let m : Memory := Finsupp.onFinset (Finset.range 873)
    (fun i => if i < 873 then word old i else 0)
    (by intro i hi; exact Finset.mem_range.mpr (by by_contra e; exact hi (ite_eq_right e)))
  refine ⟨m, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, ?_, ?_, by decide, by decide,
    by rw [height_one]; decide, Or.inl le_rfl⟩
  · refine ⟨?_, ?_, ?_⟩ <;> intro i j <;>
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0] <;> rfl
  · intro i hi
    change (if i < 873 then word old i else 0) = 0
    exact ite_eq_right (Nat.not_lt.mpr hi)

def host (pre Z after : Program) : Program :=
  pre ++ Cycle.code pre.length Z ++ (.const 250 (-1) :: after)

theorem host_placed (pre Z after : Program) :
    Guest.Placed (host pre Z after) pre.length (Cycle.code pre.length Z) := by
  intro i hi
  rw [host, List.getElem?_append_left (by rw [List.length_append]; omega),
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

/-- For every decision service satisfying the contract, all supported
exits are priced before the next instruction can overwrite the status.
The preceding and following text, as well as the old words, are arbitrary. -/
theorem tight_return {Z : Program} {K : ℕ} {T : ℕ → ℕ} {δ θ : ℝ}
    (calls : Signed.Calls Z T)
    (rate : ∀ P : ℕ, 2 ≤ P → (T P : ℝ) ≤ K * (P : ℝ) ^ (3 - δ))
    (hθ : 0 < θ) (hle : θ ≤ min δ 1) (pre after : Program) (old : ℤ) :
    let H := host pre Z after
    let R := (coefficient K 5 1 10 (addressBits pre.length) Z.length : ℝ)
    ∃ (s : State) (μ : PMF (Exit (Option (Coord 1)))),
      s.pc = pre.length ∧ s.mem 20 = old ∧ s.mem 215 = old ∧ s.mem 250 = old ∧
      s.mem 261 = old ∧ s.mem 274 = old ∧ s.mem 872 = old ∧
      Segment H s (Cycle.cap Z pre.length 1 1 258 274 873 T).ticks μ ∧
      μ.map Exit.value = Signed.law Z T one_pos A B C ∧
      ∀ y ∈ μ.support, y.state.pc = pre.length + (357+16*Z.length) ∧
        Guest.Clean 873 y.state.mem ∧ BlockABI.observe 1 y.state.mem = y.value ∧
        (y.ticks : ℝ) ≤ R ∧ (y.state.time : ℝ) ≤ R ∧
        run H 1 y.state = PMF.pure (constState y.state 250 (-1)) := by
  intro H R
  obtain ⟨m, input, a, b, c, d, e, f⟩ := tight_input old
  let s := {init m with pc := pre.length}
  have well : WellFormed s := init_wellFormed m
  have hh : height (encode A B C) ≤ TilePrice.heightBound 5 (1:ℕ).size := by
    rw [height_one]
    decide
  have room : VoteEnter.Layout 1 (padSize 1 (height (encode A B C))) 258 261 274 873 := by
    rw [height_one]
    exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  obtain ⟨_, _, μ, seg, law, _, valid, _⟩ := physical (s := s) one_pos A B C calls
    rate hθ hle hh (host_placed pre Z after) rfl well input room
  refine ⟨s, μ, rfl, a, b, c, d, e, f, seg, law, ?_⟩
  intro y hy
  obtain ⟨ret, ticks, time, _⟩ := valid y hy
  simp only [Nat.cast_one, Real.one_rpow, mul_one, show s.time = 0 from rfl, Nat.cast_zero,
    zero_add] at ticks time
  have next : y.state.pc = pre.length + (Cycle.code pre.length Z).length := ret.next
  refine ⟨by rw [next, Cycle.code_length], ret.clean, ret.observe, ticks, time, ?_⟩
  rw [run_one]
  apply step_const _ _ _ _ ret.live
  rw [next, ← List.length_append]
  unfold H host
  rw [List.getElem?_append_right le_rfl, Nat.sub_self]
  rfl

#print axioms zero_height
#print axioms journal
#print axioms spike
#print axioms spike_rate
#print axioms guest_time
#print axioms relocated_counters
#print axioms rank_zero
#print axioms height_limit
#print axioms local_zero
#print axioms rounding
#print axioms word
#print axioms tight_input
#print axioms host
#print axioms host_placed
#print axioms tight_return

end CVPRelease.CyclePrice.Boundary
