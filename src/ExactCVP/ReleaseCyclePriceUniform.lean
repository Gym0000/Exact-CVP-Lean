import ExactCVP.ReleaseCyclePriceBound

/-!
# Uniform cost in rank and input length

The hypotheses on the bank and the placement concern their binary
lengths. The numerical addresses need no uniform exponential bound.
The height and all data pointers can vary independently at every pair
of original sizes, subject to the pointwise height and layout conditions.
-/

namespace CVPRelease.CyclePrice

open LinftySVP.Algorithm CVP.Parameters CVP.Checks.AVW.Minimum
open LinkRate (const_rate scale_rate mul_zero_rate addressBits_rate)
open VoteRate (power_rate rate_of_scaled_power)

/-- Every argument of the polynomial may vary with both original sizes. -/
theorem coefficient_rate {k w s f c len : Cost}
    (hk : HasRate k 0) (hw : HasRate w 0) (hs : HasRate s 0)
    (hf : HasRate f 0) (hc : HasRate c 0) (hl : HasRate len 0) :
    HasRate (fun n L => coefficient (k n L) (w n L) (s n L) (f n L) (c n L) (len n L)) 0 := by
  have H := (hw.add (scale_rate 3 hs)).add constant_one
  have B := (hw.add (const_rate 3)).add hs
  have D := scale_rate 2 (hw.add (const_rate 4))
  have j := (hc.add hl).add (const_rate 10)
  have a := (hf.add (scale_rate 2 B)).add j
  have u := (((((constant_one.add H).add hf).add (hc.add (const_rate 9))).add hl).add
    (hk.add (scale_rate 3 B))).add B
  have vote := (mul_zero_rate (VoteRate.coefficient_rate u) (power_rate D 2)).add
    (mul_zero_rate (VoteRate.workFactor_rate u) (mul_zero_rate hk (power_rate D 3)))
  have init := mul_zero_rate (scale_rate 40000 (power_rate ((hf.add hc).add (const_rate 9)) 3))
    (power_rate (((H.add B).add hf).add constant_one) 3)
  have test := (const_rate 11).add j
  have update := scale_rate 57 ((const_rate 28).add
    (power_rate ((H.add (scale_rate 10 B)).add (const_rate 17)) 2))
  have back := ((const_rate 9).add (hc.add (const_rate 8))).add B
  have step := test.add (update.add back)
  have terminal := test.add (mul_zero_rate ((constant_one.add (scale_rate 3 a)).add
    (power_rate ((H.add a).add (const_rate 6)) 2)) (const_rate 38))
  exact init.add ((mul_zero_rate (scale_rate 28 H) (step.add vote)).add terminal)

variable {N w h base dst p F pc : Cost} {K : ℕ} {T : ℕ → ℕ} {δ θ r : ℝ}

/-- Uniform in both original arguments, for any positive side of rate
`r`. Neither the wire pointer nor the starting table address needs its
own rate hypothesis. -/
theorem padded_hasRate (Z : Program)
    (rate : ∀ P : ℕ, 2 ≤ P → (T P : ℝ) ≤ K * (P : ℝ) ^ (3 - δ))
    (hθ : 0 < θ) (hle : θ ≤ min δ 1)
    (hw : HasRate w 0) (hn : HasRate N r)
    (hf : HasRate (fun n L => addressBits (F n L)) 0)
    (hc : HasRate (fun n L => addressBits (pc n L)) 0)
    (pos : ∀ n L, 0 < N n L)
    (hh : ∀ n L, h n L ≤ TilePrice.heightBound (w n L) (N n L).size)
    (room : ∀ n L, VoteEnter.Layout (N n L) (padSize (N n L) (h n L))
      (base n L) (dst n L) (p n L) (F n L)) :
    let cost := fun n L => Cycle.cap Z (pc n L) (N n L) (h n L) (base n L) (p n L) (F n L) T
    HasRate (fun n L => (cost n L).time) ((3-θ)*r) ∧
    HasRate (fun n L => (cost n L).ticks) ((3-θ)*r) := by
  have poly := coefficient_rate (const_rate K) hw (addressBits_rate hn) hf hc (const_rate Z.length)
  have exp : 0 < 3-θ := by have := (le_min_iff.mp hle).2; linarith
  have both (n L : ℕ) := padded_rate Z (pc n L) rate hθ hle (pos n L) (hh n L) (room n L)
  exact ⟨rate_of_scaled_power poly hn exp (fun n L => (both n L).1),
    rate_of_scaled_power poly hn exp (fun n L => (both n L).2)⟩

/-- Rounding down the rank division also covers ranks below ten. -/
theorem block_side_rate : HasRate (fun n _ => 2 ^ block n) (1/10) := by
  refine ⟨0, fun η hη => ⟨1, one_pos, fun n _ => ?_⟩⟩
  rw [Nat.cast_one, one_mul, pow_zero, mul_one, Nat.cast_pow, Nat.cast_ofNat, ← expTwo_nat]
  exact expTwo_le ((block_round n).1.trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hη.le) (Nat.cast_nonneg _)))

/-- For the schedule's actual side `2 ^ block n`, both counters have
rate `(3-θ)/10`. Widths and layout may still depend on input length. -/
theorem block_hasRate (Z : Program)
    (rate : ∀ P : ℕ, 2 ≤ P → (T P : ℝ) ≤ K * (P : ℝ) ^ (3 - δ))
    (hθ : 0 < θ) (hle : θ ≤ min δ 1) (hw : HasRate w 0)
    (hf : HasRate (fun n L => addressBits (F n L)) 0)
    (hc : HasRate (fun n L => addressBits (pc n L)) 0)
    (hh : ∀ n L, h n L ≤ TilePrice.heightBound (w n L) (block n + 1))
    (room : ∀ n L, VoteEnter.Layout (2 ^ block n) (padSize (2 ^ block n) (h n L))
      (base n L) (dst n L) (p n L) (F n L)) :
    let cost := fun n L => Cycle.cap Z (pc n L) (2 ^ block n) (h n L) (base n L) (p n L) (F n L) T
    HasRate (fun n L => (cost n L).time) ((3-θ)/10) ∧
    HasRate (fun n L => (cost n L).ticks) ((3-θ)/10) := by
  rw [show (3-θ)/10 = (3-θ)*(1/10) by ring]
  exact padded_hasRate Z rate hθ hle hw block_side_rate hf hc (fun n _ => Nat.two_pow_pos (block n))
    (fun n L => by rw [Nat.size_pow]; exact hh n L) room

#print axioms coefficient_rate
#print axioms padded_hasRate
#print axioms block_side_rate
#print axioms block_hasRate

end CVPRelease.CyclePrice
