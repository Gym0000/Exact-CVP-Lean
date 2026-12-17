import ExactCVP.ReleaseMatVecEuclid

/-! # The right-to-left scan for the first nonzero sign and gcd -/

namespace CVPRelease.MatVec

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge
open scoped Matrix

variable {W : Window} {s : Memory} {n B k : ℕ} {x : Vec n} {z e : ℤ}

def tailGcd (x : Vec n) (k : ℕ) : ℕ :=
  ((Finset.univ.filter fun i : Fin n => k ≤ i.val).gcd x).natAbs

theorem tailGcd_start (x : Vec n) : tailGcd x n = 0 := by
  simp [tailGcd, Nat.not_le_of_gt (Fin.isLt _)]

theorem tailGcd_step (x : Vec n) (i : Fin n) :
    tailGcd x i.val = Nat.gcd (tailGcd x (i.val+1)) (x i).natAbs := by
  let s := Finset.univ.filter fun j : Fin n => i.val + 1 ≤ j.val
  have split : (Finset.univ.filter fun j : Fin n => i.val ≤ j.val) = insert i s := by
    ext j
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  unfold tailGcd
  rw [split, Finset.gcd_insert, ← Int.coe_gcd, Int.natAbs_natCast, Nat.gcd_comm]
  rfl

theorem tailGcd_end (x : Vec n) : (tailGcd x 0 : ℤ) = Finset.univ.gcd x := by
  simp only [tailGcd, Nat.zero_le, Finset.filter_true, Int.natCast_natAbs,
    Int.abs_eq_normalize, Finset.normalize_gcd]

theorem tailGcd_bits (h : Fits B x) (k : ℕ) : (tailGcd x k).size ≤ B := by
  let t := Finset.univ.filter fun j : Fin n => k ≤ j.val
  by_cases he : ∀ j ∈ t, x j = 0
  · have eq := Finset.gcd_eq_zero_iff.mpr he
    change (t.gcd x).natAbs.size ≤ B
    rw [eq]
    exact Nat.zero_le _
  push Not at he
  obtain ⟨j, hj, hn⟩ := he
  exact (Nat.size_le_size (Int.natAbs_le_of_dvd_ne_zero (Finset.gcd_dvd hj) hn)).trans (h j)

/-- Information about the sign at the first nonzero index of a suffix. -/
structure Sign (x : Vec n) (k : ℕ) (e : ℤ) : Prop where
  unit : e = 1 ∨ e = -1
  first : ∀ i : Fin n, k ≤ i.val → x i ≠ 0 →
    (∀ j : Fin n, k ≤ j.val → j.val < i.val → x j = 0) → e = if x i < 0 then -1 else 1

def remember (z e : ℤ) : ℤ := if 0 < z then 1 else if z < 0 then -1 else e

theorem Sign.step (i : Fin n) (h : Sign x (i.val+1) e) :
    Sign x i.val (remember (x i) e) := by
  constructor
  · have := h.unit
    unfold remember
    split_ifs <;> omega
  · intro j hj ne prev
    by_cases eq : i = j
    · subst j
      unfold remember
      split_ifs <;> omega
    · have lt : i.val < j.val := by
        have : i.val ≠ j.val := fun he => eq (Fin.ext he)
        omega
      rw [remember, prev i le_rfl lt]
      simpa using h.first j lt ne (fun l hl => prev l (by omega))

def signPrep : Ops :=
  [.mul ⟨26, by decide⟩ ⟨25, by decide⟩ ⟨20, by decide⟩,
   .const ⟨27, by decide⟩ 0,
   .sub ⟨27, by decide⟩ ⟨27, by decide⟩ ⟨25, by decide⟩]

def positiveOps : Ops := [.const ⟨23, by decide⟩ 1, .const ⟨26, by decide⟩ 0]
def negativeOps : Ops :=
  [.const ⟨23, by decide⟩ (-1), .mul ⟨25, by decide⟩ ⟨27, by decide⟩ ⟨20, by decide⟩,
   .const ⟨27, by decide⟩ 0]

def signText : Text := .seq (block signPrep)
  (.seq (.whilePos ⟨26, by decide⟩ (block positiveOps))
    (.whilePos ⟨27, by decide⟩ (block negativeOps)))

def signWrites : Finset ℕ := {23, 25, 26, 27, 256}

theorem sign_exact (room : 256 < W.hi) (one : s 20 = 1) (word : s 25 = z)
    (old : s 23 = e) (hz : bits z ≤ (W.env 0).width) :
    ∃ u k, ExactRun W signText s u k signWrites ∧ k ≤ 20 ∧
      u 25 = (z.natAbs : ℤ) ∧ u 23 = remember z e := by
  have w1 : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have w0 : bits (0 : ℤ) ≤ (W.env 0).width := Nat.zero_le _
  have wm : bits (-1 : ℤ) ≤ (W.env 0).width := w1
  have wz : bits (-z) ≤ (W.env 0).width := by
    change (-z).natAbs.size ≤ _
    rw [Int.natAbs_neg]
    exact hz
  have ctrl : ctl ∈ signWrites := by decide
  have eq : ctl = 256 := rfl
  have safe : safeBlock W signPrep s := by
    simp [signPrep, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, one, word, hz, w1, w0]
    omega
  have wr : writesIn signWrites signPrep s := by
    simp [signPrep, writesIn, Named.Op.lower, Op.writeAddress, signWrites]
  let t := evalBlock signPrep s
  have init : ExactRun W (block signPrep) s t 3 signWrites := ExactRun.ofBlock signPrep safe wr
  have regs : t 20 = 1 ∧ t 23 = e ∧ t 25 = z ∧ t 26 = z ∧ t 27 = -z := by
    simp [t, signPrep, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, one, old, word]
  obtain ⟨o, a, b, c, d⟩ := regs
  have pos : ∃ u k, ExactRun W (.whilePos 26 (block positiveOps)) t u k signWrites ∧
      k ≤ 8 ∧ u 20 = 1 ∧ u 23 = (if 0 < z then 1 else e) ∧ u 25 = z ∧ u 27 = -z := by
    have wide : bits (t 26) ≤ (W.env 0).width := c.symm ▸ hz
    by_cases on : 0 < z
    · have ps : safeBlock W positiveOps t := by
        simp [positiveOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, operands,
          memoryAddresses, w1, w0]
        omega
      have pw : writesIn signWrites positiveOps t := by
        simp [positiveOps, writesIn, Named.Op.lower, Op.writeAddress, signWrites]
      refine ⟨_, _, once (r := ⟨26, by decide⟩) room ctrl (by rw [c]; exact on) wide
        (ExactRun.ofBlock _ ps pw) ?_, by decide, ?_⟩ <;>
        simp [positiveOps, evalBlock, Op.eval, Named.Op.lower, Finsupp.update_apply, eq, on, o, b, d]
    · refine ⟨_, _, stopped (r := ⟨26, by decide⟩) room ctrl (by rw [c]; exact on) wide, by decide, ?_⟩
      simp [Finsupp.update_apply, eq, on, o, a, b, d]
  obtain ⟨u, k, left, hk, o', a', b', d'⟩ := pos
  have width : bits (u 27) ≤ (W.env 0).width := d'.symm ▸ wz
  by_cases neg : z < 0
  · have ns : safeBlock W negativeOps u := by
      simp [negativeOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
        operands, memoryAddresses, Finsupp.update_apply, d', o', wm, wz, w1, w0]
      omega
    have nw : writesIn signWrites negativeOps u := by
      simp [negativeOps, writesIn, Named.Op.lower, Op.writeAddress, signWrites]
    have reset : evalBlock negativeOps u 27 = 0 := by
      simp [negativeOps, evalBlock, Op.eval, Named.Op.lower, Finsupp.update_apply]
    have right := once (r := ⟨27, by decide⟩) room ctrl (by rw [d']; omega) width (ExactRun.ofBlock _ ns nw) reset
    refine ⟨_, _, init.seq (left.seq right), ?_, ?_⟩
    · change 3 + (k + 9) ≤ 20
      omega
    · simp [negativeOps, evalBlock, Op.eval, Named.Op.lower, Finsupp.update_apply, eq, d', o',
        remember, neg, not_lt.mpr neg.le, abs_of_neg neg]
  · have right := stopped (r := ⟨27, by decide⟩) (t := block negativeOps) room ctrl (by rw [d']; omega) width
    refine ⟨_, _, init.seq (left.seq right), by omega, ?_⟩
    simp [Finsupp.update_apply, eq, a', b', remember, neg, abs_of_nonneg (le_of_not_gt neg)]

#print axioms signText
#print axioms sign_exact

end CVPRelease.MatVec
