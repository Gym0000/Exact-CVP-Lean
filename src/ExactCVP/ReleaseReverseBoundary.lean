import ExactCVP.ReleaseReverseUsage

/-! # Empty inputs, variable prefix lengths and a two-coordinate adaptive path -/

namespace CVPRelease.Reverse

open GDD.Sampling
open Scalar (Tape)
open ScalarBounds (tapeBound ratBits)

/-- The empty input has a zero-bit tape and returns the unique vector. -/
theorem empty (w p : ℕ) (q : Fin 0 → ℚ) (c : Fin 0 → State 0 → ℚ) :
    tapeBits 0 w p = 0 ∧
    (∀ x, program w p q c x = fun _ => 0) ∧
    (Draw.uniform (Tape (tapeBits 0 w p))).map (program w p q c) = PMF.pure (fun _ => 0) := by
  have he : program w p q c = fun _ _ => 0 := Subsingleton.elim _ _
  rw [he]
  exact ⟨Nat.zero_mul _, fun _ => rfl, PMF.map_const _ _⟩

private theorem five_halves : (5 / 2 : ℚ) = ⟨5, 2, by decide, by decide⟩ := by
  have h := Rat.num_div_den (⟨5, 2, by decide, by decide⟩ : ℚ)
  change ((5 : ℤ) : ℚ) / ((2 : ℕ) : ℚ) = _ at h
  push_cast at h
  exact h

/-- With fixed squared width and precision, shifting the center by a half
changes the count from 33 to 32 and saves one index bit on every slot. -/
theorem length_boundary :
    ScalarBounds.count 1 3 1 = 33 ∧ ScalarBounds.count 1 (5/2) 1 = 32 ∧
    needed 1 1 (5/2) + ScalarBounds.attempts 1 = needed 1 1 3 := by
  have hq : (0 : ℚ) < 1 := by decide
  rw [needed_eq hq, needed_eq hq, ScalarBounds.tapeBits, ScalarBounds.tapeBits]
  rw [five_halves]
  decide

/-- Integer centers have odd window size strictly between powers of two,
so the all-ones index is invalid on every attempt. -/
theorem integer_excess (q δ : ℚ) (z : ℤ) :
    let D := ScalarDomain.shifted (z : ℚ)
    let b := scalarCeilWidth q
    let T := scalarBudgetT δ
    scalarWindowCount D b T < 2 ^ scalarIndexBits D b T := by
  dsimp only
  rw [scalarIndexBits, ScalarBounds.integer_count]
  have hr : 0 < scalarRadius (scalarCeilWidth q) (scalarBudgetT δ) := by
    rw [scalarRadius_eq]
    exact Nat.mul_pos (Nat.mul_pos (by decide) (scalarCeilWidth_pos _)) (scalarBudgetT_pos _)
  apply lt_of_le_of_ne (Nat.le_pow_clog (by decide : 1 < 2) _)
  generalize Nat.clog 2 _ = n
  cases n with
  | zero => rw [pow_zero]; omega
  | succ n => rw [pow_succ]; omega

/-- An all-ones chunk at an integral center forces a full timeout and returns
that integer, even though the reserved padding can be arbitrarily long. -/
theorem integer_ones {q : ℚ} {w p : ℕ} (hq : 0 < q) (hw : ratBits q ≤ w)
    (hp : 1 ≤ p) (z : ℤ) :
    let x : Tape (tapeBound w p) := fun _ => true
    trials p q z x = ScalarBounds.attempts p ∧ draw p q z x = z := by
  have ht : takeBits (needed p q z) (fun _ : Fin (tapeBound w p) => true) = fun _ => true :=
    funext (takeBits_apply (needed_le hq hw hp _) _)
  have he := Scalar.run_ones_of_excess (.shifted z) q (delta p) (integer_excess q (delta p) z)
  have hm : (ScalarDomain.shifted z).mode = z := by
    rw [ScalarDomain.mode, ← Int.cast_neg, round_intCast, neg_neg]
  have hj : scalarBudgetJ (scalarBudgetT (delta p)) = ScalarBounds.attempts p := by
    rw [delta_eq, ScalarBounds.scalarBudgetJ_dyadic]
  dsimp only [trials, draw, Scalar.program]
  rw [hm, hj] at he
  rw [ht]
  exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩

-- The first five bits are 01111 (index 15), followed by a zero coin.
private theorem first_roll {s h n : ℕ} (hs : s = 5) (hn : 0 < n)
    (x : Tape (n * (s + h))) (hx : ∀ j, x j = decide (0 < j.val ∧ j.val < 5)) :
    let u := Scalar.unpack s h (Scalar.chunk x (⟨0, hn⟩ : Fin n))
    u.1.val = 15 ∧ u.2.val = 0 := by
  subst s
  let t := Scalar.chunk x (⟨0, hn⟩ : Fin n)
  have hf : Scalar.front 5 h t = fun j => decide (0 < j.val ∧ j.val < 5) := by
    funext j
    simp [Scalar.front, t, Scalar.chunk, hx]
  have hb : Scalar.back 5 h t = fun _ => false := by
    funext j
    simp [Scalar.back, t, Scalar.chunk, hx]
  change (Scalar.word (Scalar.front 5 h t)).val = 15 ∧ (Scalar.word (Scalar.back 5 h t)).val = 0
  rw [hf, hb, Scalar.word_false]
  decide

private theorem early_result (p : ℕ) (q a : ℚ) {b : ℕ} (x : Tape b) :
    let s := Scalar.parameters (.shifted a) q (delta p)
    0 < s.limit → s.count = 32 → s.indexBits = 5 → s.value 15 = 2 → 0 < s.numerator 2 →
    needed p q a ≤ b → (∀ j, x j = decide (0 < j.val ∧ j.val < 5)) →
    trials p q a x = 1 ∧ draw p q a x = 2 := by
  intro s hn hc hi hv ha hf hx
  let y : Tape s.bits := takeBits s.bits x
  have hy (j : Fin s.bits) : y j = decide (0 < j.val ∧ j.val < 5) :=
    (takeBits_apply hf x j).trans (hx _)
  have e : s.run y = (1, 2) := by
    apply Scalar.Params.run_first s y hn 2
    rw [Scalar.Params.accepted_iff]
    obtain ⟨h₁, h₂⟩ := first_roll (h := s.h) hi hn y hy
    rw [h₁, h₂, hc, hv]
    exact ⟨by decide, rfl, ha⟩
  exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩

private theorem param_limit (p : ℕ) (q a : ℚ) :
    0 < (Scalar.parameters (.shifted a) q (delta p)).limit := by
  rw [Scalar.parameters_eq]
  exact scalarBudgetJ_pos (scalarBudgetT_pos _)

private theorem param_count {p : ℕ} {q a : ℚ} (hq : 0 < q) (hcount : ScalarBounds.count q a p = 32) :
    (Scalar.parameters (.shifted a) q (delta p)).count = 32 := by
  rw [Scalar.parameters_eq, delta_eq]
  exact (ScalarBounds.count_eq hq a p).symm.trans hcount

private theorem param_index (s : Scalar.Params) (hc : s.count = 32) : s.indexBits = 5 := by
  rw [Scalar.Params.indexBits, hc, show 32 = 2 ^ 5 from rfl, Nat.clog_pow 2 5 (by decide)]

private theorem param_value {p : ℕ} {q a : ℚ} (hq : 0 < q)
    (hlo : ScalarBounds.lower a (ScalarBounds.radius q p) = -13) :
    (Scalar.parameters (.shifted a) q (delta p)).value 15 = 2 := by
  rw [Scalar.parameters_eq, delta_eq]
  change scalarWindowValue (.shifted a) _ _ 15 = 2
  rw [scalarWindowValue, ← ScalarBounds.lower_eq, ← ScalarBounds.radius_eq hq, hlo]
  decide

private theorem param_numerator (p : ℕ) (q a : ℚ) (hm : (ScalarDomain.shifted a).mode = 2) :
    0 < (Scalar.parameters (.shifted a) q (delta p)).numerator 2 := by
  have hh : 0 < Scalar.coinBits (delta p) := by
    rw [Scalar.coinBits_eq]
    exact Nat.add_pos_left (by decide : 0 < 3) _
  apply Scalar.numerator_pos_of_zero (.shifted a) q hh
  rw [scalarRelativeExponent, hm, sub_self, zero_div]

/-- At the half tie, the lower mode is accepted by the first slot with
index 15 and zero coin. Arithmetic on the grid is discharged by its error bound. -/
theorem first_accept :
    let x : Tape (tapeBound 1 1) := fun j => decide (0 < j.val ∧ j.val < 5)
    trials 1 1 (5/2) x = 1 ∧ draw 1 1 (5/2) x = 2 := by
  intro x
  have hq : (0 : ℚ) < 1 := by decide
  have hw : ratBits 1 ≤ 1 := by decide
  have hc := param_count hq length_boundary.2.1
  have hv : ScalarBounds.lower (5/2) (ScalarBounds.radius 1 1) = -13 := by
    rw [five_halves]
    decide
  have hm : (ScalarDomain.shifted (5/2)).mode = 2 := by
    rw [← ScalarBounds.nearest_eq, five_halves]
    decide
  exact early_result 1 1 (5/2) x (param_limit _ _ _) hc (param_index _ hc) (param_value hq hv)
    (param_numerator _ _ _ hm) (needed_le hq hw le_rfl (5/2)) (fun _ => rfl)

/-- Two calls written in execution order. The second center argument
already contains the value obtained from the last chunk. -/
theorem two_steps {w p : ℕ} {q : Fin 2 → ℚ} {c : Fin 2 → State 2 → ℚ}
    {x : Tape (tapeBits 2 w p)} {a b : ℤ}
    (hlast : draw p (q 1) (c 1 (fun _ => 0)) (Scalar.chunk (n := 2) (w := tapeBound w p) x 1) = b)
    (hfirst : draw p (q 0) (c 0 ![0, b]) (Scalar.chunk (n := 2) (w := tapeBound w p) x 0) = a) :
    program w p q c x = ![a, b] := by
  have h₀ : before (0 : Fin 2) ![a, b] = ![0, b] := by
    funext j
    fin_cases j <;> rfl
  have h₁ : before (1 : Fin 2) ![a, b] = fun _ => 0 := before_last _
  apply (program_eq_iff _ _ _ _ _ _).mpr
  intro i
  fin_cases i
  · rw [← h₀] at hfirst
    exact hfirst.symm
  · rw [← h₁] at hlast
    exact hlast.symm

/-- A single tape with an all-ones last chunk and an early success in
the first chunk. The last result changes both the center and the number
of requested bits at coordinate zero. -/
theorem adaptive_boundary :
    let x : Tape (tapeBits 2 1 1) := fun j =>
      if j.val < tapeBound 1 1 then decide (0 < j.val ∧ j.val < 5) else true
    let c : Fin 2 → State 2 → ℚ := fun i z => if i = 0 ∧ z 1 = 3 then 5/2 else 3
    program 1 1 (fun _ => 1) c x = ![2, 3] := by
  intro x c
  have h₀ : Scalar.chunk (n := 2) (w := tapeBound 1 1) x 0 =
      fun j => decide (0 < j.val ∧ j.val < 5) := by
    funext j
    simp [Scalar.chunk, x]
  have h₁ : Scalar.chunk (n := 2) (w := tapeBound 1 1) x 1 = fun _ => true := by
    funext j
    simp [Scalar.chunk, x]
  have hq : (0 : ℚ) < 1 := by decide
  have hw : ratBits 1 ≤ 1 := by decide
  apply two_steps
  · rw [h₁, show c 1 (fun _ => 0) = 3 from rfl]
    have he := (integer_ones hq hw le_rfl 3).2
    push_cast at he
    exact he
  · rw [h₀, show c 0 ![0, 3] = 5/2 from rfl]
    exact first_accept.2

end CVPRelease.Reverse
