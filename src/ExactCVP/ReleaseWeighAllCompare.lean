import ExactCVP.ReleaseWeighAllScan

/-!
# Signed comparison and replacement

The strict test computes old numerator times new denominator minus new
numerator times old denominator. Equality keeps both old fields.
-/

namespace CVPRelease.WeighAll

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open ScalarBounds (ratBits ratBits_le)
open IntegerTable (build rowText rowWrites RowInputs coinWidth)
open Suffix (minimum lookup)


/-- Register representation of the running minimum. -/
structure Best (x : Fraction) (m : Memory) : Prop where
  num : m 215 = x.num
  den : m 216 = (x.den : ℤ)

def testWrites : Finset ℕ := {20, 21, 215, 216, 256}

def replaceText : Text :=
  block [.const r[20] 0, .add r[215] r[213] r[20], .add r[216] r[214] r[20]]

def difference : Text :=
  block [.mul r[20] r[215] r[214], .mul r[21] r[213] r[216], .sub r[20] r[20] r[21]]

def choose : Text := .ifPos r[20] replaceText .skip

def compareText : Text := .seq difference choose

/-- Index zero seeds the minimum without reading either old field. -/
def minStep : Text := .ifPos r[33] compareText replaceText

variable {W : Window} {m : Memory} {x y : Fraction} {w : ℕ}

theorem gap_pos (y x : Fraction) : 0 < cross y x ↔ x.value < y.value := by
  rw [← not_le, ← not_le, ← neg_nonneg, ← cross_nonneg, cross, cross, neg_sub]

theorem replace_run (room : ctl < W.hi) (score : Score x m)
    (hx : fieldBits x ≤ (W.env 0).width) :
    Runs W replaceText m 3 testWrites (Best x) := by
  have xn : bits x.num ≤ (W.env 0).width := (fieldBits_le.mp hx).1
  have xd : addressBits x.den ≤ (W.env 0).width := (fieldBits_le.mp hx).2
  change 256 < W.hi at room
  apply Runs.block
  · simp [safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, memoryAddresses,
      operands, Finsupp.update_apply, score.num, score.den, xn, xd, show bits (0 : ℤ) = 0 from rfl]
    omega
  · simp [testWrites, writesIn, Named.Op.lower, Op.writeAddress]
  · constructor <;> simp [evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      score.num, score.den]

theorem difference_run (room : ctl < W.hi) (wide : 2*w+1 ≤ (W.env 0).width)
    (score : Score x m) (old : Best y m) (hx : fieldBits x ≤ w) (hy : fieldBits y ≤ w) :
    Runs W difference m 3 testWrites
      (fun u => u 20 = cross y x ∧ Score x u ∧ Best y u) := by
  obtain ⟨l, r, _⟩ := cross_width hy hx
  have small : w ≤ (W.env 0).width := by omega
  have lw : bits (y.num * (x.den : ℤ)) ≤ (W.env 0).width := l.trans (by omega)
  have rw' : bits (x.num * (y.den : ℤ)) ≤ (W.env 0).width := r.trans (by omega)
  have xn : bits x.num ≤ (W.env 0).width := (fieldBits_le.mp hx).1.trans small
  have xd : addressBits x.den ≤ (W.env 0).width := (fieldBits_le.mp hx).2.trans small
  have yn : bits y.num ≤ (W.env 0).width := (fieldBits_le.mp hy).1.trans small
  have yd : addressBits y.den ≤ (W.env 0).width := (fieldBits_le.mp hy).2.trans small
  change 256 < W.hi at room
  apply Runs.block
  · simp [safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, memoryAddresses,
      operands, Finsupp.update_apply, score.num, score.den, old.num, old.den, xn, xd, yn, yd, lw, rw']
    omega
  · simp [testWrites, writesIn, Named.Op.lower, Op.writeAddress]
  · refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      simp [cross, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
        score.num, score.den, old.num, old.den]

theorem compare_run (room : ctl < W.hi) (wide : 2*w+1 ≤ (W.env 0).width)
    (score : Score x m) (old : Best y m) (hx : fieldBits x ≤ w) (hy : fieldBits y ≤ w) :
    Runs W compareText m 7 testWrites (Best (if x.value < y.value then x else y)) := by
  apply (difference_run room wide score old hx hy).seq_same (j := 4)
  rintro u _ ⟨diff, sx, sy⟩
  have wd : bits (u 20) ≤ (W.env 0).width := by
    rw [diff]
    exact (cross_width hy hx).2.2.trans wide
  by_cases on : 0 < u 20
  · have lt := (gap_pos y x).mp (diff ▸ on)
    rw [ite_eq_left lt]
    obtain ⟨z, k, path, budget, val, fr, pre⟩ := replace_run room sx (hx.trans (by omega))
    have tr := (show Build.Trace W testWrites replaceText u z k from ⟨path, fr, pre⟩).ifPos
      (r := r[20]) (b := .skip) on room wd
    exact ⟨_, _, tr.steps, by omega, val, tr.frame, tr.writes⟩
  · have le : y.value ≤ x.value := le_of_not_gt fun lt => on (diff.symm ▸ (gap_pos y x).mpr lt)
    rw [ite_eq_right (not_lt.mpr le)]
    have tr := (Build.Trace.skip W testWrites u).ifNonpos (r := r[20])
      (a := replaceText) on room wd (by simp [testWrites, show ctl = 256 from rfl])
    refine ⟨_, _, tr.steps, by decide, ?_, tr.frame, tr.writes⟩
    constructor <;> simp [Finsupp.update_apply, show ctl = 256 from rfl, sy.num, sy.den]

theorem seed_run (room : ctl < W.hi) (idx : m 33 = 0) (score : Score x m)
    (hx : fieldBits x ≤ (W.env 0).width) :
    Runs W minStep m 8 testWrites (Best x) := by
  obtain ⟨z, k, path, budget, val, fr, pre⟩ := replace_run room score hx
  have off : ¬ 0 < m 33 := by simp [idx]
  have wd : bits (m 33) ≤ (W.env 0).width := by rw [idx]; exact Nat.zero_le _
  have tr := (show Build.Trace W testWrites replaceText m z k from ⟨path, fr, pre⟩).ifNonpos
    (r := r[33]) (a := compareText) off room wd (by simp [testWrites, show ctl = 256 from rfl])
  refine ⟨_, _, tr.steps, by omega, ?_, tr.frame, tr.writes⟩
  constructor <;> simp [Finsupp.update_apply, show ctl = 256 from rfl, val.num, val.den]

theorem later_run (room : ctl < W.hi) (wide : 2*w+1 ≤ (W.env 0).width)
    (on : 0 < m 33) (wi : bits (m 33) ≤ (W.env 0).width)
    (score : Score x m) (old : Best y m) (hx : fieldBits x ≤ w) (hy : fieldBits y ≤ w) :
    Runs W minStep m 8 testWrites (Best (if x.value < y.value then x else y)) := by
  obtain ⟨z, k, path, budget, val, fr, pre⟩ := compare_run room wide score old hx hy
  have tr := (show Build.Trace W testWrites compareText m z k from ⟨path, fr, pre⟩).ifPos
    (r := r[33]) (b := replaceText) on room wi
  exact ⟨_, _, tr.steps, by omega, val, tr.frame, tr.writes⟩

#print axioms minStep
#print axioms compare_run
#print axioms seed_run
#print axioms later_run

end CVPRelease.WeighAll
