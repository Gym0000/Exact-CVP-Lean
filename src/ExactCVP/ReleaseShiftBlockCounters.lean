import ExactCVP.ReleaseShiftBlockChecked

/-!
# Operand certificates for the imported Setup texts

The public Setup contracts already include time and the write prefix.
To retain each read width as well, use the same texts and the size
recurrence in the strengthened loop rule.
-/

namespace CVPRelease.ShiftBlock

open CVP.Checks.AVW CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

open Setup (sizeText powText loopWrites halveOps doubleOps size_half size_self bits_nat)

variable {W : Window} {m : Memory} {n : ℕ}

private theorem initCounter {z : ℤ} (room : 256 < W.hi) (vz : bits z ≤ (W.env 0).width)
    (v : m 20 = (n : ℤ)) :
    Checked W (.atom (.const r[21] z)) m 1 loopWrites (fun u => u 20 = (n : ℤ) ∧ u 21 = z) := by
  apply Checked.atom
  · simp [Named.Op.lower]
  · simp [safeOp, Named.Op.lower, Op.instruction, operands, memoryAddresses, vz]
    omega
  · simp [Named.Op.lower, Op.writeAddress, loopWrites]
  · simp [Named.Op.lower, Op.eval, Finsupp.update_apply, v]

private def Quotient (total j : ℕ) (m : Memory) : Prop :=
  ∃ x : ℕ, m 20 = (x : ℤ) ∧ x.size = j ∧ j ≤ total ∧ m 21 = ((total-j : ℕ) : ℤ)

theorem size_checked (room : 256 < W.hi) (large : 2 ≤ (W.env 0).width)
    (wide : n.size ≤ (W.env 0).width) (v : m 20 = (n : ℤ)) :
    Checked W sizeText m (1 + (n.size * 7 + 3)) loopWrites (fun u => u 21 = (n.size : ℤ)) := by
  refine (initCounter (z := 0) room (Nat.zero_le _) v).seq_same ?_
  rintro s _ ⟨x0,y0⟩
  refine Checked.whilePos (r := r[20]) (ticks := 4) (I := Quotient n.size) room (by decide)
    ⟨n,x0,rfl,le_rfl,by simp [y0]⟩ ?_ ?_ ?_
  · rintro j t ⟨x,xv,sz,le,_⟩
    change (0 < t 20 ↔ j ≠ 0) ∧ bits (t 20) ≤ _
    rw [xv, bits_nat, Int.natCast_pos, ← Nat.size_pos, sz]
    omega
  · rintro j t ⟨x,xv,sz,le,yv⟩
    have wx : addressBits x ≤ (W.env 0).width := by change x.size ≤ _; omega
    have wy : addressBits (n.size - (j+1)) ≤ (W.env 0).width :=
      (size_self _).trans (by omega)
    have one : bits (1 : ℤ) ≤ (W.env 0).width := (show 1 ≤ 2 by decide).trans large
    have two : bits (2 : ℤ) ≤ (W.env 0).width := large
    have half := size_half (Nat.size_pos.mp (show 0 < x.size by omega))
    refine Checked.block halveOps ?_ ?_ ⟨x/2,?_,by omega,by omega,?_⟩
    · simp [halveOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, operands,
        memoryAddresses, Finsupp.update_apply, xv, yv, one, two, wx, wy]
      omega
    · simp [halveOps, writesIn, Named.Op.lower, Op.writeAddress, loopWrites]
    · simp [halveOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, xv,
        show ctl = 256 from rfl]
    · simp [halveOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, yv,
        show ctl = 256 from rfl]
      omega
  · rintro t ⟨x,_,_,_,val⟩
    simpa [Finsupp.update_apply,show ctl = 256 from rfl] using val

private def PowerState (total j : ℕ) (m : Memory) : Prop :=
  j ≤ total ∧ m 20 = (j : ℤ) ∧ m 21 = ((2^(total-j) : ℕ) : ℤ)

theorem pow_checked (room : 256 < W.hi) (large : 2 ≤ (W.env 0).width)
    (wide : n+1 ≤ (W.env 0).width) (v : m 20 = (n : ℤ)) :
    Checked W powText m (1 + (n * 6 + 3)) loopWrites (fun u => u 21 = ((2^n : ℕ) : ℤ)) := by
  have one : bits (1 : ℤ) ≤ (W.env 0).width := (show 1 ≤ 2 by decide).trans large
  refine (initCounter room one v).seq_same ?_
  rintro s _ ⟨x0,y0⟩
  refine Checked.whilePos (r := r[20]) (ticks := 3) (I := PowerState n) room (by decide)
    ⟨le_rfl,x0,by simp [y0]⟩ ?_ ?_ ?_
  · rintro j t ⟨le,vx,_⟩
    change (0 < t 20 ↔ j ≠ 0) ∧ bits (t 20) ≤ _
    rw [vx,bits_nat]
    exact ⟨by omega,(size_self j).trans (by omega)⟩
  · rintro j t ⟨le,xv,yv⟩
    have wx : bits (t 20) ≤ (W.env 0).width := by
      rw [xv,bits_nat]
      exact (size_self _).trans (by omega)
    have wy : bits (t 21) ≤ (W.env 0).width := by
      rw [yv,bits_nat,Nat.size_pow]
      omega
    refine Checked.block doubleOps ?_ ?_ ⟨by omega,?_,?_⟩
    · simp [doubleOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, operands,
        memoryAddresses, Finsupp.update_apply, one, wx, wy]
      omega
    · simp [doubleOps, writesIn, Named.Op.lower, Op.writeAddress, loopWrites]
    · simp [doubleOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, xv,
        show ctl = 256 from rfl]
    · rw [show n-j = n-(j+1)+1 by omega, pow_succ]
      simp [doubleOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, yv,
        show ctl = 256 from rfl, mul_two]
  · rintro t ⟨_,_,val⟩
    simpa [Finsupp.update_apply,show ctl = 256 from rfl] using val

#print axioms size_checked
#print axioms pow_checked

end CVPRelease.ShiftBlock
