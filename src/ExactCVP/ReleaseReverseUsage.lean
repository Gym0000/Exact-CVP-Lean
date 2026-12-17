import ExactCVP.ReleaseReversePath

/-!
# Invariance under changing unused bits

Count entire attempted slots, even for an invalid index. Agreement through
those slots on the first run forces the same adaptive trajectory on the
second. This covers both unused attempts and padding beyond the scalar tape.
-/

namespace CVPRelease.Reverse

open GDD.Sampling
open Scalar (Tape scanFrom)
open ScalarBounds (tapeBound ratBits)

variable {d b w p : ℕ} {q : Fin d → ℚ}

private theorem scanFrom_prefix {n : ℕ} (f g : Fin n → Option ℤ) (z : ℤ)
    (left done : ℕ) (fit : done + left ≤ n) :
    let r := scanFrom f z left done fit
    done ≤ r.1 ∧ ((∀ i : Fin n, i.val < r.1 → f i = g i) → r = scanFrom g z left done fit) := by
  induction left generalizing done with
  | zero => simp [scanFrom]
  | succ left ih =>
    have next : done + 1 + left ≤ n := by omega
    let j : Fin n := ⟨done, by omega⟩
    have h := ih (done + 1) next
    simp only [scanFrom]
    cases e : f j with
    | some k =>
      refine ⟨Nat.le_succ done, fun hfg => ?_⟩
      rw [← hfg j (Nat.lt_succ_self done), e]
    | none =>
      refine ⟨(Nat.le_succ done).trans h.1, fun hfg => ?_⟩
      rw [← hfg j h.1, e]
      exact h.2 hfg

/-- Invariance of both the count and the return value for the streaming scan. -/
theorem scan_prefix {n : ℕ} (step : Tape b → Option ℤ) (z : ℤ) (x y : Tape (n * b))
    (h : ∀ j : Fin (n * b), j.val < (Scalar.scan step z n x).1 * b → x j = y j) :
    Scalar.scan step z n x = Scalar.scan step z n y := by
  apply (scanFrom_prefix (fun i : Fin n => step (Scalar.chunk x i))
    (fun i => step (Scalar.chunk y i)) z n 0 (Nat.le_of_eq (Nat.zero_add n))).2
  intro i hi
  apply congrArg step
  funext j
  apply h (address i j)
  change i.val * b + j.val < _
  exact (Nat.add_lt_add_left j.isLt _).trans_le
    ((Nat.succ_mul i.val b) ▸ Nat.mul_le_mul_right b hi :
      i.val * b + b ≤ (Scalar.scan step z n x).1 * b)

/-- Length through the last attempted slot, measured within this chunk. -/
def usedBits (p : ℕ) (q a : ℚ) (x : Tape b) : ℕ :=
  let s := Scalar.parameters (.shifted a) q (delta p)
  trials p q a x * (s.indexBits + s.h)

theorem usedBits_eq {q : ℚ} (hq : 0 < q) (p : ℕ) (a : ℚ) (x : Tape b) :
    usedBits p q a x =
      trials p q a x * (ScalarBounds.indexBits q a p + ScalarBounds.coinBits p) := by
  rw [usedBits, Scalar.parameters_eq, ScalarBounds.indexBits_eq hq,
    ← ScalarBounds.scalarBudgetCoinBits_eq, ← delta_eq]
  rfl

theorem usedBits_le {q : ℚ} (hq : 0 < q) (hw : ratBits q ≤ w) (hp : 1 ≤ p)
    (a : ℚ) (x : Tape (tapeBound w p)) : usedBits p q a x ≤ needed p q a := by
  rw [usedBits_eq hq]
  exact (draw_path hq hw hp a x).slots

/-- Changing bits after the attempted slots preserves the whole scalar result. -/
theorem draw_congr (p : ℕ) (q a : ℚ) (x y : Tape b)
    (h : ∀ j : Fin b, j.val < usedBits p q a x → x j = y j) :
    trials p q a x = trials p q a y ∧ draw p q a x = draw p q a y := by
  let s := Scalar.parameters (.shifted a) q (delta p)
  let f := fun t => s.attempt (Scalar.unpack s.indexBits s.h t)
  have e : s.run (takeBits s.bits x) = s.run (takeBits s.bits y) := by
    apply scan_prefix (n := s.limit) f s.mode
    intro j hj
    unfold takeBits
    split
    · rename_i hj'
      exact h ⟨j.val, hj'⟩ hj
    · rfl
  exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩

/-- Characterization by the individual calls. The reverse order makes
these equations determine a unique vector. -/
theorem program_eq_iff (w p : ℕ) (q : Fin d → ℚ) (c : Fin d → State d → ℚ)
    (x : Tape (tapeBits d w p)) (z : State d) :
    program w p q c x = z ↔
      ∀ i, z i = draw p (q i) (c i (before i z)) (Scalar.chunk (w := tapeBound w p) x i) := by
  constructor
  · rintro rfl
    exact program_apply w p q c x
  · intro h
    funext i
    induction i using WellFoundedGT.induction with
    | ind i ih =>
      rw [program_apply, before_congr ih]
      exact (h i).symm

/-- Bit usage in the original coordinate numbering on a given run. -/
def usage (w p : ℕ) (q : Fin d → ℚ) (c : Fin d → State d → ℚ)
    (x : Tape (tapeBits d w p)) (i : Fin d) : ℕ :=
  usedBits p (q i) (c i (before i (program w p q c x))) (Scalar.chunk (w := tapeBound w p) x i)

/-- Only compare the attempted slots of the first execution. Their lengths
and centers need not be predicted or checked separately for the second. -/
theorem program_congr (w p : ℕ) (q : Fin d → ℚ) (c : Fin d → State d → ℚ)
    (x y : Tape (tapeBits d w p))
    (h : ∀ i (j : Fin (tapeBound w p)), j.val < usage w p q c x i →
      x (address i j) = y (address i j)) :
    program w p q c x = program w p q c y ∧ usage w p q c x = usage w p q c y := by
  have hs (i : Fin d) := draw_congr p (q i) (c i (before i (program w p q c x)))
    (Scalar.chunk (w := tapeBound w p) x i) (Scalar.chunk y i) (h i)
  have he : program w p q c y = program w p q c x := by
    apply (program_eq_iff _ _ _ _ _ _).mpr
    intro i
    exact (program_apply w p q c x i).trans (hs i).2
  refine ⟨he.symm, ?_⟩
  funext i
  unfold usage usedBits
  rw [he, (hs i).1]

/-- In particular the padding beyond each requested scalar prefix can be
replaced without knowing the stopping counts. -/
theorem program_eq_of_prefix (hq : ∀ i, 0 < q i) (hw : ∀ i, ratBits (q i) ≤ w)
    (hp : 1 ≤ p) (c : Fin d → State d → ℚ) (x y : Tape (tapeBits d w p))
    (h : ∀ i (j : Fin (tapeBound w p)),
      j.val < needed p (q i) (c i (before i (program w p q c x))) →
      x (address i j) = y (address i j)) :
    program w p q c x = program w p q c y :=
  (program_congr w p q c x y (fun i j hj =>
    h i j (hj.trans_le (usedBits_le (hq i) (hw i) hp _ _)))).1

/-- Total attempted bit count is bounded by the sum of the actual scalar
prefix lengths, which in turn fits in the single polynomial reservation. -/
theorem usage_le (hq : ∀ i, 0 < q i) (hw : ∀ i, ratBits (q i) ≤ w) (hp : 1 ≤ p)
    (c : Fin d → State d → ℚ) (x : Tape (tapeBits d w p)) :
    let z := program w p q c x
    let lengths := fun i => needed p (q i) (c i (before i z))
    (∑ i, usage w p q c x i) ≤ ∑ i, lengths i ∧ (∑ i, lengths i) ≤ tapeBits d w p := by
  refine ⟨Finset.sum_le_sum (fun i _ => usedBits_le (hq i) (hw i) hp _ _), ?_⟩
  refine (Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => needed_le (hq i) (hw i) hp (c i (before i (program w p q c x))))).trans_eq ?_
  simp [tapeBits]

end CVPRelease.Reverse
