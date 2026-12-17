import ExactCVP.ReleaseShiftBlockCounters

/-!
# Signed comparison in the charged machine

A positive difference is reset to zero. A nonpositive one survives.
The short loop runs at most once and includes the compiler transfers.
-/
namespace CVPRelease.ShiftBlock

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

def clipText : Text := .whilePos r[28] (.atom (.const r[28] 0))

def minText (a b : Fin 256) : Text :=
  .seq (.seq (.atom (.sub r[28] b a)) clipText) (.atom (.add a a r[28]))

def maxText (a b : Fin 256) : Text :=
  .seq (.seq (.atom (.sub r[28] a b)) clipText) (.atom (.sub a a r[28]))

def cmpWrites (a : Fin 256) : Finset ℕ := {a.val, 28, 256}

variable {W : Window} {m : Memory} {x y : ℤ} {w : ℕ} {a b : Fin 256}

theorem clip_run (room : 256 < W.hi) (v : m 28 = x)
    (wide : bits x ≤ (W.env 0).width) :
    Checked W clipText m 7 {28, 256} (fun u => u 28 = min x 0) := by
  have ctrl : ctl ∈ ({28, 256} : Finset ℕ) := by decide
  have wx : bits (m 28) ≤ (W.env 0).width := v.symm ▸ wide
  by_cases pos : 0 < m 28
  · have reset : Checked W (.atom (.const r[28] 0)) m 1 {28, 256} (fun u => u 28 = 0) := by
      apply Checked.atom
      · simp [Named.Op.lower]
      · simp [safeOp, Named.Op.lower, Op.instruction, memoryAddresses, operands, show bits (0 : ℤ) = 0 from rfl]
        omega
      · simp [Named.Op.lower, Op.writeAddress]
      · simp [Named.Op.lower, Op.eval]
    obtain ⟨u, k, step, hk, val, fr, pre, reads⟩ := reset
    have zero : (u.update ctl 1) 28 = 0 := by
      simp [Finsupp.update_apply, show ctl = 256 from rfl, val]
    have off : ¬0 < (u.update ctl 1) 28 := by omega
    have wz : bits ((u.update ctl 1) 28) ≤ (W.env 0).width := by
      rw [zero]
      exact Nat.zero_le _
    refine ⟨_, _, Steps.whileMore (r := r[28]) pos room wx step
      (Steps.whileDone off room wz), by omega, ?_,
      (fr.update ctrl 1).update ctrl 1,
      prefixIn_whileMore pos ctrl step pre (prefixIn_whileDone off ctrl),
      ReadsIn.more (r := r[28]) pos wx step reads (ReadsIn.done off wz)⟩
    simp [Finsupp.update_apply, show ctl = 256 from rfl, val, min_eq_right (show 0 ≤ x by omega)]
  · refine ⟨_, 3, Steps.whileDone (r := r[28]) pos room wx, by decide, ?_,
      (SameOutside.refl _ m).update ctrl 1, prefixIn_whileDone pos ctrl, ReadsIn.done pos wx⟩
    simp [Finsupp.update_apply, show ctl = 256 from rfl, v, min_eq_left (show x ≤ 0 by omega)]

private theorem diff_run (room : 256 < W.hi) (xa : m a.val = x) (yb : m b.val = y)
    (wx : bits x ≤ w) (wy : bits y ≤ w) (fit : w + 1 ≤ (W.env 0).width) :
    Checked W (.seq (.atom (.sub r[28] a b)) clipText) m 8 {28, 256}
      (fun u => u 28 = min (x-y) 0) := by
  have sub : Checked W (.atom (.sub r[28] a b)) m 1 {28, 256} (fun u => u 28 = x-y) := by
    apply Checked.atom
    · simp [Named.Op.lower]
    · have := a.isLt
      have := b.isLt
      simp [safeOp, Named.Op.lower, Op.instruction, memoryAddresses, operands, xa, yb]
      omega
    · simp [Named.Op.lower, Op.writeAddress]
    · simp [Named.Op.lower, Op.eval, xa, yb]
  exact sub.seq_same fun _ _ h => clip_run room h ((bits_sub_bound x y wx wy).trans fit)

private theorem clip_bits (wx : bits x ≤ w) (wy : bits y ≤ w) :
    bits (min (x-y) 0) ≤ w + 1 := by
  rcases le_total (x-y) 0 with h | h
  · rw [min_eq_left h]
    exact bits_sub_bound _ _ wx wy
  · rw [min_eq_right h]
    exact Nat.zero_le _

theorem min_run (room : 256 < W.hi) (ne : a.val ≠ 28)
    (xa : m a.val = x) (yb : m b.val = y)
    (wx : bits x ≤ w) (wy : bits y ≤ w) (fit : w + 1 ≤ (W.env 0).width) :
    Checked W (minText a b) m 9 (cmpWrites a) (fun u => u a.val = min x y) := by
  have diff := diff_run room yb xa wy wx fit
  have aux : Checked W (.seq (.atom (.sub r[28] b a)) clipText) m 8 (cmpWrites a)
      (fun u => u 28 = min (y-x) 0 ∧ u a.val = x) :=
    diff.mono (Finset.subset_insert ..) le_rfl fun _ fr z =>
      ⟨z, (fr _ (by simp [ne, a.isLt.ne])).trans xa⟩
  refine aux.seq_same (j := 1) ?_
  rintro u _ ⟨z, v⟩
  apply Checked.atom
  · simp [Named.Op.lower]
  · have := a.isLt
    have small := clip_bits wy wx
    simp [safeOp, Named.Op.lower, Op.instruction, memoryAddresses, operands, v, z]
    omega
  · simp [Named.Op.lower, Op.writeAddress, cmpWrites]
  · simp [Named.Op.lower, Op.eval, v, z]
    omega

theorem max_run (room : 256 < W.hi) (ne : a.val ≠ 28)
    (xa : m a.val = x) (yb : m b.val = y)
    (wx : bits x ≤ w) (wy : bits y ≤ w) (fit : w + 1 ≤ (W.env 0).width) :
    Checked W (maxText a b) m 9 (cmpWrites a) (fun u => u a.val = max x y) := by
  have diff := diff_run room xa yb wx wy fit
  have aux : Checked W (.seq (.atom (.sub r[28] a b)) clipText) m 8 (cmpWrites a)
      (fun u => u 28 = min (x-y) 0 ∧ u a.val = x) :=
    diff.mono (Finset.subset_insert ..) le_rfl fun _ fr z =>
      ⟨z, (fr _ (by simp [ne, a.isLt.ne])).trans xa⟩
  refine aux.seq_same (j := 1) ?_
  rintro u _ ⟨z, v⟩
  apply Checked.atom
  · simp [Named.Op.lower]
  · have := a.isLt
    have small := clip_bits wx wy
    simp [safeOp, Named.Op.lower, Op.instruction, memoryAddresses, operands, v, z]
    omega
  · simp [Named.Op.lower, Op.writeAddress, cmpWrites]
  · simp [Named.Op.lower, Op.eval, v, z]
    omega

#print axioms minText
#print axioms maxText
#print axioms min_run
#print axioms max_run

end CVPRelease.ShiftBlock
