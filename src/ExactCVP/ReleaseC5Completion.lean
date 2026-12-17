import ExactCVP.ReleaseC5CompletionLoop

/-! Fixed returning program for C5.completion, including the empty rank.
Step, operand and frame bounds refer to this same physical execution. -/

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Completion
open Algorithm Structured Kit C5

def code : Text := .ifPos 50 (.seq start loopCode) .skip
def stepBound (d B : ℕ) := 30+7*(d*d)+7*d+(39+30*B+17*d)*(d-1)
def magnitude {d} (z : Coeff d) := max 1 (Finset.univ.sup fun i => (z i).natAbs)

theorem entryMagnitude {d} (z : Coeff d) (i : Fin d) : (z i).natAbs ≤ magnitude z :=
  (Finset.le_sup (s := Finset.univ) (f := fun i => (z i).natAbs) (Finset.mem_univ i)).trans (le_max_right ..)

theorem magnitude_size {d} (z : Coeff d) : (magnitude z).size ≤ zwidth z := by
  have pos : 0 < zwidth z := by unfold zwidth; omega
  have small (i : Fin d) : (z i).natAbs.size ≤ zwidth z := by
    have h := Finset.single_le_sum (f := fun t : Fin d => (z t).natAbs.size+1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    unfold zwidth; omega
  apply Nat.size_le.mpr
  apply Nat.lt_of_le_pred (by positivity)
  apply max_le
  · have h := Nat.one_lt_two_pow (n := zwidth z) (by omega)
    exact Nat.le_pred_of_lt h
  · apply Finset.sup_le
    intro i _
    have h := (Nat.lt_size_self (z i).natAbs).trans_le (Nat.pow_le_pow_right (by decide) (small i))
    exact Nat.le_pred_of_lt h

theorem stepBound_le_fee {d} (z : Coeff d) :
    stepBound d (magnitude z).size ≤ arithmeticFee (zwidth z) := by
  let Z := zwidth z
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d)))
    (f := fun _ => 1) (g := fun i : Fin d => (z i).natAbs.size+1) (fun _ _ => Nat.le_add_left ..)
  have rank : d ≤ Z := by simpa [Z,zwidth] using hsum.trans (Nat.le_add_left _ 1)
  have bitsBound : (magnitude z).size ≤ Z := magnitude_size z
  have terms := Nat.mul_le_mul (show 39+30*(magnitude z).size+17*d ≤ 39+47*Z by omega)
    (show d-1 ≤ Z by omega)
  have sq := Nat.mul_le_mul rank rank
  have exp := Nat.mul_le_mul_left 64 (Nat.pow_le_pow_right (n := Z+2) (by omega) (by decide : 2 ≤ 8))
  unfold stepBound arithmeticFee
  change _ ≤ 64*(Z+2)^8
  apply le_trans _ exp
  nlinarith

/-- Rank and pointers are read from registers. At rank zero only the false
branch executes. For positive rank the uniform ceiling is independent of
dirty words in the destination and in unused bank registers. -/
theorem run {w d} (l : Layout w d) (z : Coeff d) {m : Memory} (port : Ports l z m)
    (wide : requiredWidth d (magnitude z) ≤ (w.env 0).width) :
    ∃ t k, Steps w code m t k ∧ k ≤ stepBound d (magnitude z).size ∧
      SameOutside (writes l.mat d) m t ∧ Ports l z t ∧ Columns.Stored t l.mat (C5.completion z) := by
  let K := magnitude z
  have room := l.room; have above := l.matrixAbove; have sq := Nat.le_mul_self d
  have bankRoom : ctl < w.hi := by change 256 < _; omega
  have rankWidth : bits (m 50) ≤ (w.env 0).width := port.rank ▸ addressWidth (show d ≤ w.hi by omega)
  by_cases zero : d=0
  · subst d
    have off : ¬0 < m 50 := by rw [port.rank]; decide
    have keep := (SameOutside.refl (writes l.mat 0) m).update (show ctl ∈ writes l.mat 0 by simp [writes]) 1
    exact ⟨_,_,Steps.ifFalse off bankRoom rankWidth (Steps.skip w m),by simp [stepBound],keep,
      port.keep keep,fun i => Fin.elim0 i⟩
  · have pos := Nat.pos_of_ne_zero zero
    have kw : K.size ≤ (w.env 0).width := by change requiredWidth d K ≤ _ at wide; unfold requiredWidth at wide; omega
    obtain ⟨v,i,setup,sc,f,ready⟩ := start_run l z K pos port (entryMagnitude z) kw
    obtain ⟨t,j,loop,lc,g,rep⟩ := loop_run l z pos K (le_max_left ..) (entryMagnitude z) wide ready
    have on : 0 < m 50 := by rw [port.rank]; exact_mod_cast pos
    refine ⟨t,_,Steps.ifTrue on bankRoom rankWidth (setup.seq loop),?_,f.trans g,port.keep (f.trans g),rep⟩
    change 1+(i+j) ≤ stepBound d K.size
    unfold stepBound; omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.Completion
