import ExactCVP.ReleaseParityRowsStraight

/-!
# Exact clock for the two inner loops of the existing pilot hash

These refinements use the pilot's blocks, loop invariants and arithmetic
postconditions. Neither read-only pointer has to precede the other.
-/

namespace CVPRelease.ParityRows

open LinftySVP.Algorithm (Memory addressBits bits State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives (coinFree)
open Edge (TableAt FitsTable ExactRun)
open Split (IntTable)
open Pilot

open Pilot.B Pilot.B.HashRAM

variable {W : Window} {s : Memory} {ep ap q n k : ℕ}
  {e : Fin k → Bool} {a : Fin k → Fin n → Bool} {x : Fin n → Bool}

theorem dot_exact {row : Fin n → Bool} (al : 256 < ap) (ql : 256 < q)
    (ha : ap+n ≤ W.hi) (hq : q+n ≤ W.hi)
    (rn : s 201 = (n : ℤ)) (matrix : s 31 = (ap : ℤ)) (point : s 41 = (q : ℤ))
    (ra : bitsAt s ap row) (rx : bitsAt s q x) :
    ∃ z, ExactRun W dotCode s z (5+(n*(11+3)+3)) (work 30) ∧
      z 21 = ((B.dot row x).toNat : ℤ) ∧ z 23 = 1 ∧ z 24 = 2 := by
  have room : 256 < W.hi := by omega
  have bound : n ≤ W.hi := by omega
  have start := dotInit_run row x room bound rn
  obtain ⟨y, first, initial⟩ :=
    (straight_block dotInit (by simp [dotInit, Named.Op.lower])).exact_run start
  have body : Straight dotBody 11 :=
    (straight_block B.HashRAM.dotProduct (by simp [B.HashRAM.dotProduct, Named.Op.lower])).seq
      (straight_block dotAdvance (by simp [dotAdvance, Named.Op.lower]))
  have loop : ∃ z, ExactRun W (.whilePos 20 dotBody) y z (n*(11+3)+3) (work 30) ∧
      dotInv row x n z := by
    apply forward_exact (I := dotInv row x) room (ctrl_work _) bound initial
    · exact fun _ _ h => h.1
    · intro i v h
      simpa [dotInv, Finsupp.update_apply, ctl_eq] using h
    · intro i v fv inv
      have f := first.frame.trans fv
      exact body.exact_run (dotBody_run al ql ha hq ((f 31 (by simp [in_work])).trans matrix)
        ((f 41 (by simp [in_work])).trans point) i
        ((f _ (by rw [in_work]; omega)).trans (ra i))
        ((f _ (by rw [in_work]; omega)).trans (rx i)) inv)
  obtain ⟨z, rest, done⟩ := loop
  exact ⟨z, first.seq rest, by rw [done.2.1, partial_full], done.2.2.2⟩

theorem fold_exact (i : Fin k) (lo : 256 < ep) (al : 256 < ap) (ql : 256 < q)
    (he : ep+k ≤ W.hi) (ha : ap+k*n ≤ W.hi) (hq : q+n ≤ W.hi)
    (keys : 2^k ≤ W.hi) (rn : s 201 = (n : ℤ)) (point : s 41 = (q : ℤ))
    (maskBit : s (ep+i.val) = B.tag (e i))
    (row : bitsAt s (ap+i.val*n) (a i)) (input : bitsAt s q x)
    (inv : rowInv e a x ep ap i.val s) :
    ∃ z, ExactRun W rowBody s z (5+(n*(11+3)+3)+11) (work 40) ∧
      rowInv e a x ep ap (i.val+1) z := by
  obtain ⟨y, prod, bit, one, two⟩ :=
    dot_exact (by omega) ql (rowEnd i ha) hq rn inv.2.1 point row input
  have f := prod.frame
  have reg := (f 201 (by simp [in_work])).trans rn
  have em := (f (ep+i.val) (by rw [in_work]; omega)).trans maskBit
  have keep : rowInv e a x ep ap i.val y := by
    simp only [rowInv, f 30 (by simp [in_work]), f 31 (by simp [in_work]),
      f 32 (by simp [in_work]), f 33 (by simp [in_work]), f 34 (by simp [in_work])]
    exact inv
  obtain ⟨z, tail, next⟩ := (straight_block rowFold (by simp [rowFold, Named.Op.lower])).exact_run
    (rowFold_run i (by omega) he ha keys reg em bit one two keep)
  exact ⟨z, (prod.enlarge (work_mono (by decide : 30 ≤ 40))).seq tail, next⟩

/-- Exact counterpart of the order-independent row contract. -/
theorem row_exact (lo : 256 < ep) (al : 256 < ap) (ql : 256 < q)
    (he : ep+k ≤ W.hi) (ha : ap+k*n ≤ W.hi) (hq : q+n ≤ W.hi) (keys : 2^k ≤ W.hi)
    (rn : s 201 = (n : ℤ)) (rk : s 203 = (k : ℤ))
    (re : s 206 = (ep : ℤ)) (ra : s 207 = (ap : ℤ)) (point : s 41 = (q : ℤ))
    (maskBits : bitsAt s ep e) (rows : ∀ i, bitsAt s (ap+i.val*n) (a i))
    (input : bitsAt s q x) :
    ∃ z, ExactRun W rowCode s z (rowTicks k n) (work 40) ∧
      z 33 = (B.hash a x : ℤ) ∧ z 34 = (Nat.xor (B.hash a x) (B.mask e) : ℤ) := by
  have room : 256 < W.hi := by omega
  have bound : k ≤ W.hi := by omega
  have start := rowInit_run e a x room bound (by omega) (by omega) rk re ra
  obtain ⟨y, first, initial⟩ :=
    (straight_block rowInit (by simp [rowInit, Named.Op.lower])).exact_run start
  have loop : ∃ z, ExactRun W (.whilePos 30 rowBody) y z
      (k*((5+(n*(11+3)+3)+11)+3)+3) (work 40) ∧ rowInv e a x ep ap k z := by
    apply forward_exact (I := rowInv e a x ep ap) room (ctrl_work _) bound initial
    · exact fun _ _ h => h.1
    · intro i v h
      simpa [rowInv, Finsupp.update_apply, ctl_eq] using h
    · intro i v fv inv
      have f := first.frame.trans fv
      exact fold_exact i lo al ql he ha hq keys
        ((f 201 (by simp [in_work])).trans rn) ((f 41 (by simp [in_work])).trans point)
        ((f _ (by rw [in_work]; omega)).trans (maskBits i))
        (bitsAt_frame (rows i) f (fun _ => by rw [in_work]; omega))
        (bitsAt_frame input f (fun _ => by rw [in_work]; omega)) inv
  obtain ⟨z, rest, done⟩ := loop
  refine ⟨z, first.seq rest, ?_⟩
  rw [← digits_masked, ← digits_hash]
  exact done.2.2.2

#print axioms dot_exact
#print axioms fold_exact
#print axioms row_exact

end CVPRelease.ParityRows
