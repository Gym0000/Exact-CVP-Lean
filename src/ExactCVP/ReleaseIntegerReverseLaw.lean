import ExactCVP.ReleaseIntegerSampler
import ExactCVP.ReleaseReverse

/-!
# A flat bit tape for the integer series sampler

Each coordinate owns the same reservation as in the reverse reader. Only
the scalar program changes. In particular its prefix length may still
depend on the suffix, and its acceptance threshold uses the unreduced
exponent numerator and denominator.
-/

namespace CVPRelease.IntegerReverse

open GDD.Sampling
open Scalar (Tape)
open ScalarBounds (tapeBound ratBits)

export Reverse (State tapeBits tapeBits_eq delta delta_eq before before_congr before_last
  address address_inj takeBits takeBits_apply needed needed_le needed_eq idealKernel ideal_mass)

variable {d b w p : ℕ} {q : Fin d → ℚ}

/-- The scalar call on the requested prefix of one reserved chunk. -/
def draw (p : ℕ) (q a : ℚ) (x : Tape b) : ℤ :=
  IntegerSampler.program q a (delta p) (takeBits (needed p q a) x)

/-- Draw from right to left, using chunk number `i` for position `i`. -/
def program (w p : ℕ) (q : Fin d → ℚ) (c : Fin d → State d → ℚ)
    (x : Tape (tapeBits d w p)) : State d :=
  Reverse.loop d (fun i z => draw p (q i) (c i z))
    (Scalar.chunk (n := d) (w := tapeBound w p) x)

/-- Local law on the scalar program's own unpadded tape. -/
noncomputable def kernel (p : ℕ) (q : Fin d → ℚ) (c : Fin d → State d → ℚ)
    (i : Fin d) (z : State d) : PMF ℤ :=
  (Draw.uniform (Tape (needed p (q i) (c i z)))).map
    (IntegerSampler.program (q i) (c i z) (delta p))

theorem kernel_eq (p : ℕ) (q : Fin d → ℚ) (c : Fin d → State d → ℚ)
    (i : Fin d) (z : State d) :
    let δ : ℚ := 1 / 2 ^ p
    let h := scalarBudgetCoinBits δ
    kernel p q c i z = scalarSampler (.shifted (c i z)) (q i) δ h
      (IntegerSampler.ticket (q i) (c i z) h) := by
  refine (IntegerSampler.law (q i) (c i z) (delta p)).trans ?_
  exact congrArg (fun t => scalarSampler (.shifted (c i z)) (q i) t (scalarBudgetCoinBits t)
    (IntegerSampler.ticket (q i) (c i z) (scalarBudgetCoinBits t))) (delta_eq p)

/-- The prefix projection is uniform for each fixed value of the state. -/
theorem draw_law (hq : ∀ i, 0 < q i) (hw : ∀ i, ratBits (q i) ≤ w)
    (hp : 1 ≤ p) (c : Fin d → State d → ℚ) (i : Fin d) (z : State d) :
    (Draw.uniform (Tape (tapeBound w p))).map (draw p (q i) (c i z)) =
      kernel p q c i z := by
  have h := Reverse.takeBits_law (needed_le (hq i) (hw i) hp (c i z))
  let f := IntegerSampler.program (q i) (c i z) (delta p)
  exact (PMF.map_comp _ _ f).symm.trans (congrArg (PMF.map f) h)

/-- Exact adaptive joint law. The center is evaluated after each preceding draw. -/
theorem program_law (hq : ∀ i, 0 < q i) (hw : ∀ i, ratBits (q i) ≤ w)
    (hp : 1 ≤ p) (c : Fin d → State d → ℚ) :
    (Draw.uniform (Tape (tapeBits d w p))).map (program w p q c) =
      reversePMF 0 d (kernel p q c) := by
  have h := Reverse.loop_law _ _ (draw_law hq hw hp c)
  rw [← Reverse.chunks_law d (tapeBound w p), PMF.map_comp] at h
  exact h

/-- The implemented reverse law written directly with the integer series coin. -/
theorem sampler_law (hq : ∀ i, 0 < q i) (hw : ∀ i, ratBits (q i) ≤ w)
    (hp : 1 ≤ p) (c : Fin d → State d → ℚ) :
    let δ : ℚ := 1 / 2 ^ p
    let h := scalarBudgetCoinBits δ
    (Draw.uniform (Tape (tapeBits d w p))).map (program w p q c) =
      reversePMF 0 d (fun i z => scalarSampler (.shifted (c i z)) (q i) δ h
        (fun k => Series.coin h (ScalarBounds.exponentNum (q i) (c i z) k)
          (ScalarBounds.exponentDen (q i) (c i z)))) := by
  rw [program_law hq hw hp]
  exact congrArg (reversePMF 0 d) (funext fun i => funext fun z => kernel_eq p q c i z)

/-- No center-size or reachability restriction is needed for the local error. -/
theorem kernel_tv (hq : ∀ i, 0 < q i) (p : ℕ) (c : Fin d → State d → ℚ)
    (i : Fin d) (z : State d) :
    GDD.Prob.tvDist (kernel p q c i z) (idealKernel q c hq i z) ≤ 1 / (2 : ℝ) ^ p := by
  have hδ : 0 < delta p := (delta_eq p).symm ▸ ScalarBounds.dyadic_pos p
  refine (IntegerSampler.release (hq i) hδ (c i z)).2.2.trans_eq ?_
  rw [delta_eq]
  push_cast
  rfl

theorem reverse_tv (hq : ∀ i, 0 < q i) (p : ℕ) (c : Fin d → State d → ℚ) :
    GDD.Prob.tvDist (reversePMF 0 d (kernel p q c))
      (reversePMF 0 d (idealKernel q c hq)) ≤ (d : ℝ) / 2 ^ p := by
  refine (tvDist_reversePMF_le 0 d _ _ (fun _ => 1 / (2 : ℝ) ^ p)
    (kernel_tv hq p c)).trans_eq ?_
  simp [div_eq_mul_inv]

theorem program_tv (hq : ∀ i, 0 < q i) (hw : ∀ i, ratBits (q i) ≤ w)
    (hp : 1 ≤ p) (c : Fin d → State d → ℚ) :
    GDD.Prob.tvDist ((Draw.uniform (Tape (tapeBits d w p))).map (program w p q c))
      (reversePMF 0 d (idealKernel q c hq)) ≤ (d : ℝ) / 2 ^ p := by
  rw [program_law hq hw hp]
  exact reverse_tv hq p c

theorem fairBits_law (hq : ∀ i, 0 < q i) (hw : ∀ i, ratBits (q i) ≤ w)
    (hp : 1 ≤ p) (c : Fin d → State d → ℚ) :
    (Draw.fairBits (tapeBits d w p)).map (program w p q c) =
      reversePMF 0 d (kernel p q c) := by
  rw [Draw.fairBits_uniform, program_law hq hw hp]

theorem fairBits_tv (hq : ∀ i, 0 < q i) (hw : ∀ i, ratBits (q i) ≤ w)
    (hp : 1 ≤ p) (c : Fin d → State d → ℚ) :
    GDD.Prob.tvDist ((Draw.fairBits (tapeBits d w p)).map (program w p q c))
      (reversePMF 0 d (idealKernel q c hq)) ≤ (d : ℝ) / 2 ^ p := by
  rw [Draw.fairBits_uniform]
  exact program_tv hq hw hp c

theorem program_apply (w p : ℕ) (q : Fin d → ℚ) (c : Fin d → State d → ℚ)
    (x : Tape (tapeBits d w p)) (i : Fin d) :
    program w p q c x i = draw p (q i) (c i (before i (program w p q c x)))
      (Scalar.chunk (w := tapeBound w p) x i) :=
  Reverse.loop_apply (fun j z => draw p (q j) (c j z))
    (Scalar.chunk (n := d) (w := tapeBound w p) x) i

/-- Each requested bit comes from its original flat address. The extension
by zero in `takeBits` is never needed under the reservation hypotheses. -/
theorem program_read (hq : ∀ i, 0 < q i) (hw : ∀ i, ratBits (q i) ≤ w)
    (hp : 1 ≤ p) (c : Fin d → State d → ℚ) (x : Tape (tapeBits d w p)) (i : Fin d) :
    let z := program w p q c x
    let a := c i (before i z)
    z i = IntegerSampler.program (q i) a (delta p)
      (fun j => x (address i (j.castLE (needed_le (hq i) (hw i) hp a)))) := by
  refine (program_apply w p q c x i).trans ?_
  exact congrArg (IntegerSampler.program _ _ _)
    (funext (takeBits_apply (needed_le (hq i) (hw i) hp _) (Scalar.chunk x i)))

theorem program_mass (hq : ∀ i, 0 < q i) (hw : ∀ i, ratBits (q i) ≤ w)
    (hp : 1 ≤ p) (c : Fin d → State d → ℚ) (z : State d) :
    (Draw.uniform (Tape (tapeBits d w p))).map (program w p q c) z =
      ∏ i, kernel p q c i (before i z) (z i) := by
  rw [program_law hq hw hp, Reverse.reversePMF_mass]

#print axioms kernel
#print axioms kernel_eq
#print axioms draw_law
#print axioms kernel_tv
#print axioms reverse_tv
#print axioms program_apply

end CVPRelease.IntegerReverse
