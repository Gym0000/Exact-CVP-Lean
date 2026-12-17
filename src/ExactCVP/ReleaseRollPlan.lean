import ExactCVP.ReleaseRollRun

/-!
# Relating the returned registers to rejection sampling

All identities here are pointwise. Reindexing changes the expression for a
length, leaving the bit at each offset unchanged. The physical reader does
not evaluate the ticket or branch on it.
-/

namespace CVPRelease.Roll
open GDD.Sampling
open LinftySVP.Algorithm (Memory bits)
open SamplingABI

/-- Write the integer sampler's dyadic parameters in register terminology. -/
def params (q c : ℚ) (p : ℕ) : Scalar.Params :=
  ⟨ScalarBounds.attempts p, h p, count q c p, fun i => lo q c p + i,
    ScalarBounds.nearest c, IntegerSampler.ticket q c (h p)⟩

theorem plan_eq {q : ℚ} (hq : 0 < q) (c : ℚ) (p : ℕ) :
    IntegerSampler.plan q c (1 / 2 ^ p) = params q c p := by
  rw [IntegerSampler.plan_eq, params, count_eq hq, lo_eq hq, ScalarBounds.nearest_eq,
    ScalarBounds.scalarBudgetJ_dyadic, ScalarBounds.scalarBudgetCoinBits_eq,
    ScalarBounds.scalarBudgetT_eq]
  rfl

theorem indexSize_eq {q : ℚ} (hq : 0 < q) (c : ℚ) (p : ℕ) :
    indexSize q c p = (IntegerSampler.plan q c (1 / 2 ^ p)).indexBits := by
  rw [plan_eq hq]
  rfl

theorem blockSize_eq {q : ℚ} (hq : 0 < q) (c : ℚ) (p : ℕ) :
    blockSize q c p = (IntegerSampler.plan q c (1 / 2 ^ p)).indexBits +
      (IntegerSampler.plan q c (1 / 2 ^ p)).h :=
  congrArg (fun a : Scalar.Params => a.indexBits + a.h) (plan_eq hq c p).symm

theorem attempt_reindex {a d : Scalar.Params} (e : a = d)
    (x : Scalar.Tape (a.indexBits + a.h)) :
    d.attempt (Scalar.unpack d.indexBits d.h
      (Scalar.reindex (congrArg (fun r : Scalar.Params => r.indexBits + r.h) e) x)) =
      a.attempt (Scalar.unpack a.indexBits a.h x) := by
  cases e
  rfl

variable {q c : ℚ} {p i u : ℕ} {k : ℤ}

/-- The ABI consumes both fields of a roll even if its first comparison fails. -/
theorem attempt_eq (r : Scalar.Roll (indexSize q c p) (h p)) :
    (params q c p).attempt r = test q c p r.1.val r.2.val := rfl

/-- A single machine block and the actual integer plan have identical outcomes. -/
theorem plan_attempt (hq : 0 < q) (x : Scalar.Tape (blockSize q c p)) :
    let a := IntegerSampler.plan q c (1 / 2 ^ p)
    let r := Scalar.unpack (indexSize q c p) (h p) x
    a.attempt (Scalar.unpack a.indexBits a.h (Scalar.reindex (blockSize_eq hq c p) x)) =
      test q c p r.1.val r.2.val :=
  attempt_reindex (plan_eq hq c p).symm x

theorem test_some_iff :
    test q c p i u = some k ↔ i < count q c p ∧ k = lo q c p + i ∧
      u < IntegerSampler.ticket q c (h p) k := by
  unfold test
  split
  · dsimp only
    split <;> simp_all [eq_comm]
  · simp_all

theorem test_none_iff :
    test q c p i u = none ↔ count q c p ≤ i ∨
      IntegerSampler.ticket q c (h p) (lo q c p + i) ≤ u := by
  unfold test
  split
  · dsimp only
    split <;> simp_all
  · simp_all

theorem invalid_index (bad : count q c p ≤ i) : test q c p i u = none :=
  test_none_iff.mpr (.inl bad)

/-- The boundary draw itself fails. -/
theorem at_threshold :
    test q c p i (IntegerSampler.ticket q c (h p) (lo q c p + i)) = none :=
  test_none_iff.mpr (.inr le_rfl)

/-- A zero ticket rejects every coin, including the all-zero word. -/
theorem zero_mass (zero : IntegerSampler.ticket q c (h p) (lo q c p + i) = 0) :
    test q c p i u = none :=
  test_none_iff.mpr (.inr (zero.trans_le (Nat.zero_le _)))

/-- The polynomial coin returns zero also at exact equality with its cutoff. -/
theorem cutoff (high : Int.ofNat (h p) * ScalarBounds.exponentDen q c ≤
    ScalarBounds.exponentNum q c (lo q c p + i)) : test q c p i u = none := by
  apply zero_mass
  rw [IntegerSampler.ticket, Series.coin, ite_eq_left high]

variable {m v : Memory} {src : ℕ} {x : Scalar.Tape (blockSize q c p)}

theorem OutputAt.values (out : OutputAt m v q c p src x) :
    ((v 240).toNat, (v 241).toNat) =
      ((Scalar.unpack (indexSize q c p) (h p) x).1.val,
       (Scalar.unpack (indexSize q c p) (h p) x).2.val) := by
  rw [out.words.index, out.words.coin, Int.toNat_natCast, Int.toNat_natCast]

theorem word_width {n : ℕ} (z : Scalar.Tape n) : bits ((Scalar.word z).val : ℤ) ≤ n := by
  rw [word_val]
  simpa only [List.length_ofFn] using Draw.pack_bits (List.ofFn z)

theorem OutputAt.widths (out : OutputAt m v q c p src x) :
    bits (v 240) ≤ indexSize q c p ∧ bits (v 241) ≤ h p := by
  rw [out.words.index, out.words.coin]
  exact ⟨word_width (Scalar.front (indexSize q c p) (h p) x),
    word_width (Scalar.back (indexSize q c p) (h p) x)⟩

/-- The value of the ABI test on the actual output words, without a validity
premise on either word. -/
theorem OutputAt.attempt (out : OutputAt m v q c p src x) (hq : 0 < q) :
    let a := IntegerSampler.plan q c (1 / 2 ^ p)
    test q c p (v 240).toNat (v 241).toNat =
      a.attempt (Scalar.unpack a.indexBits a.h (Scalar.reindex (blockSize_eq hq c p) x)) := by
  rw [out.words.index, out.words.coin, Int.toNat_natCast, Int.toNat_natCast]
  exact (plan_attempt hq x).symm

/-- First success on the designated consecutive rolls gives both the true
attempt count and the answer, including exhaustion and the mode fallback. -/
theorem plan_run (hq : 0 < q) (tape : Scalar.Tape (tapeSize q c p)) :
    (IntegerSampler.plan q c (1 / 2 ^ p)).run
      (Scalar.reindex (tape_eq hq c p) tape) =
    firstAccepted (fun r : Scalar.Roll (indexSize q c p) (h p) => test q c p r.1.val r.2.val)
      (ScalarBounds.nearest c)
      (Scalar.blocks (Scalar.unpack (indexSize q c p) (h p)) (ScalarBounds.attempts p) tape) :=
  (Scalar.Params.run_congr (plan_eq hq c p).symm tape).symm.trans
    (Scalar.Params.run_eq (params q c p) tape)

theorem program_eq (hq : 0 < q) (tape : Scalar.Tape (tapeSize q c p)) :
    IntegerSampler.program q c (1 / 2 ^ p) (Scalar.reindex (tape_eq hq c p) tape) =
    (firstAccepted (fun r : Scalar.Roll (indexSize q c p) (h p) => test q c p r.1.val r.2.val)
      (ScalarBounds.nearest c)
      (Scalar.blocks (Scalar.unpack (indexSize q c p) (h p)) (ScalarBounds.attempts p) tape)).2 :=
  congrArg Prod.snd (plan_run hq tape)

end CVPRelease.Roll
