import ExactCVP.ReleaseBranchBounds

/-! # Charged conditional execution and the signed comparison instruction sequence -/

namespace CVPRelease.Branch

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Parameters (Schedule hot labels cold)
open Regime (logarithm pad height)

variable {W : Window} {m : Memory} {r : Fin 256} {yes no : Text}
  {E : Finset ℕ} {k : ℕ} {post next : Memory → Prop}

/-- The true arm costs one test in addition to the chosen code. -/
theorem take_yes (room : 256 < W.hi) (word : bits (m r.val) ≤ (W.env 0).width)
    (on : 0 < m r.val) (h : Runs W yes m k E post) :
    Runs W (.ifPos r yes no) m (1+k) E post := by
  obtain ⟨u, j, path, cost, result, frame, pre⟩ := h
  have t : Build.Trace W E yes m u j := ⟨path, frame, pre⟩
  have f := Build.Trace.ifPos (b := no) on room word t
  exact ⟨u, _, f.steps, Nat.add_le_add_left cost 1, result, f.frame, f.writes⟩

/-- On the false arm the compiler performs a two-instruction transfer.
The postcondition sees the resulting control cell. -/
theorem take_no (room : 256 < W.hi) (word : bits (m r.val) ≤ (W.env 0).width)
    (off : ¬ 0 < m r.val) (ctrl : 256 ∈ E) (h : Runs W no m k E post)
    (done : ∀ u, SameOutside E m u → post u → next (u.update 256 1)) :
    Runs W (.ifPos r yes no) m (1+k+2) E next := by
  obtain ⟨u, j, path, cost, result, frame, pre⟩ := h
  have t : Build.Trace W E no m u j := ⟨path, frame, pre⟩
  have f := Build.Trace.ifNonpos (a := yes) off room word ctrl t
  exact ⟨_, _, f.steps, by omega, done u frame result, f.frame, f.writes⟩

theorem clear_run (room : 256 < W.hi) (target : 30 ∈ E) :
    Runs W clearFlag m 1 E (fun u => u 30 = 0) := by
  apply Runs.atom
  · simp [Named.Op.lower]
  · have zero : bits (0 : ℤ) ≤ (W.env 0).width := Nat.zero_le _
    simp [safeOp, Named.Op.lower, Op.instruction, operands, memoryAddresses, zero]
    omega
  · exact target
  · simp [Named.Op.lower, Op.eval, Finsupp.update_apply]

private theorem diff_run {a b : Fin 256} {x y : ℕ} (room : 256 < W.hi)
    (wx : x.size ≤ (W.env 0).width) (wy : y.size ≤ (W.env 0).width)
    (left : m a.val = (x : ℤ)) (right : m b.val = (y : ℤ)) :
    Runs W (.atom (.sub r[50] a b)) m 1 checkWrites
      (fun u => u 50 = (x : ℤ) - y ∧ u 30 = m 30) := by
  apply Runs.atom
  · simp [Named.Op.lower]
  · have ha : a.val < W.hi := a.isLt.trans room
    have hb : b.val < W.hi := b.isLt.trans room
    simp [safeOp, Named.Op.lower, Op.instruction, operands, memoryAddresses,
      left, right, ha, hb, addressBits, FasterSVP.RAM.bitsN, wx, wy]
    omega
  · simp [Named.Op.lower, Op.writeAddress, checkWrites]
  · simp [Named.Op.lower, Op.eval, Finsupp.update_apply, left, right]

/-- The subtraction is over integers, so equality and negative differences
both leave the accumulated Boolean unchanged. -/
theorem requireLE_run {a b : Fin 256} {x y w : ℕ} {v : Bool}
    (room : 256 < W.hi) (wide : w + 1 ≤ (W.env 0).width)
    (wx : x.size ≤ w) (wy : y.size ≤ w)
    (left : m a.val = (x : ℤ)) (right : m b.val = (y : ℤ))
    (flag : m 30 = (v.toNat : ℤ)) :
    Runs W (requireLE a b) m 4 checkWrites
      (fun u => u 30 = ((v && decide (x ≤ y)).toNat : ℤ)) := by
  have fit : w ≤ (W.env 0).width := by omega
  apply (diff_run room (wx.trans fit) (wy.trans fit) left right).seq_same (j := 3)
  rintro u _ ⟨diff, old⟩
  have word : bits (u 50) ≤ (W.env 0).width := by
    rw [diff]
    exact (bits_sub_bound (x : ℤ) (y : ℤ) (L := w) wx wy).trans wide
  by_cases le : x ≤ y
  · have off : ¬ 0 < u 50 := by omega
    apply take_no (r := r[50]) room word off (by decide)
      (Runs.skip W u checkWrites (post := fun z => z 30 = m 30) old)
    intro z _ hz
    simp [Finsupp.update_apply, hz, flag, le]
  · have on : 0 < u 50 := by omega
    have take := take_yes (r := r[50]) (no := .skip) room word on
      (clear_run (E := checkWrites) room (by decide))
    apply take.mono (Finset.Subset.refl _) (by decide)
    intro z _ hz
    simp [hz, le]

#print axioms requireLE_run

end CVPRelease.Branch
