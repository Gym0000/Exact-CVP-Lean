import ExactCVP.ReleaseKernelRAMPlaced

/-! # Separate contracts for empty, zero, invertible and rejected inputs -/

namespace CVPRelease.KernelRAM

open LinftySVP.Algorithm (Memory bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Layered.Main.Impl.ReduceBasis.Columns (Stored)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open GDD.External.GFH (Residues)
open GDD.External.SD16 (firstNonzero firstNonzero_eq_none_iff firstNonzero_eq_some_iff)

variable {W : Window} {s u : Memory} {p q n P : ℕ} {z : Residues n P}

theorem first_at (j : Fin n) (hnz : z j ≠ 0) (earlier : ∀ i < j, z i = 0) :
    Forced.firstIndex (fun i => (z i).val) = some j := by
  rw [Forced.firstIndex_eq z _ (fun i => ZMod.val_eq_zero (z i))]
  exact firstNonzero_eq_some_iff.mpr ⟨hnz, earlier⟩

theorem change_first (j : Fin n) (hnz : z j ≠ 0) (earlier : ∀ i < j, z i = 0) :
    change z = if (z j).val.gcd P = 1 then some (Forced.pivotEntries z j) else none := by
  rw [change, ite_eq_right (Nat.zero_lt_of_lt j.isLt).ne', Forced.computeChange,
    first_at j hnz earlier]

theorem change_zero (hn : 0 < n) (hz : ∀ i, z i = 0) :
    change z = some (Forced.identityEntries n) := by
  have none : firstNonzero z = none := firstNonzero_eq_none_iff.mpr (funext hz)
  rw [change, ite_eq_right hn.ne', Forced.computeChange,
    Forced.firstIndex_eq z _ (fun i => ZMod.val_eq_zero (z i)), none]

variable [NeZero P]

theorem reject_run (l : Layout W p q n) (h : Input p q z s) (hw : width P.size ≤ W.width)
    (bad : change z = none) :
    Runs W code s (selectTicks n P.size + 4) scratch (fun u => u 227 = 0) := by
  obtain ⟨v,k,start,rate,t⟩ := select_exact l h hw
  have off : ¬0 < v 46 := by
    intro on
    rw [t.change_test, ite_eq_left on] at bad
    contradiction
  obtain ⟨u,last,flag⟩ := dispatch_reject l t off
  have all := start.seq last
  exact ⟨u,_,all.steps,Nat.add_le_add_right rate 4,flag,all.frame,all.writes⟩

theorem empty_run {z : Residues 0 P} (l : Layout W p q 0) (h : Input p q z s)
    (hw : width P.size ≤ W.width) :
    Runs W code s (selectTicks 0 P.size + 4) scratch (fun u => u 227 = 0) :=
  reject_run l h hw rfl

/-- A later unit cannot rescue a failed gcd test at the first nonzero. -/
theorem nonunit_run (l : Layout W p q n) (h : Input p q z s) (hw : width P.size ≤ W.width)
    (j : Fin n) (hnz : z j ≠ 0) (earlier : ∀ i < j, z i = 0) (bad : (z j).val.gcd P ≠ 1) :
    Runs W code s (selectTicks n P.size + 4) scratch (fun u => u 227 = 0) :=
  reject_run l h hw ((change_first j hnz earlier).trans (ite_eq_right bad))

theorem accept_matrix {D : Forced.IntMatrix n} (l : Layout W p q n) (h : Input p q z s)
    (hw : width P.size ≤ W.width) (ok : change z = some D) :
    Runs W code s (ticks n P.size) (writes q n) (fun u =>
      u 227 = 1 ∧ Stored u q D ∧ WordsAt u q (zm D)) := by
  have exec := machine l h hw
  rw [ok] at exec
  exact exec.result fun _ _ out => ⟨out.1,out.2,out.words⟩

theorem zero_run (l : Layout W p q n) (h : Input p q z s) (hw : width P.size ≤ W.width)
    (hn : 0 < n) (hz : ∀ i, z i = 0) :
    Runs W code s (ticks n P.size) (writes q n)
      (fun u => u 227 = 1 ∧ Stored u q (Forced.identityEntries n)) :=
  (accept_matrix l h hw (change_zero hn hz)).result fun _ _ out => ⟨out.1,out.2.1⟩

theorem modulus_one_run {z : Residues n 1} (l : Layout W p q n) (h : Input p q z s)
    (hw : width (1 : ℕ).size ≤ W.width) (hn : 0 < n) :
    Runs W code s (ticks n (1 : ℕ).size) (writes q n)
      (fun u => u 227 = 1 ∧ Stored u q (Forced.identityEntries n)) :=
  zero_run l h hw hn (fun _ => Subsingleton.elim ..)

theorem unit_run (l : Layout W p q n) (h : Input p q z s) (hw : width P.size ≤ W.width)
    (j : Fin n) (hnz : z j ≠ 0) (earlier : ∀ i < j, z i = 0) (ok : (z j).val.gcd P = 1) :
    Runs W code s (ticks n P.size) (writes q n)
      (fun u => u 227 = 1 ∧ Stored u q (Forced.pivotEntries z j)) :=
  (accept_matrix l h hw ((change_first j hnz earlier).trans (ite_eq_left ok))).result
    fun _ _ out => ⟨out.1,out.2.1⟩

#print axioms empty_run
#print axioms nonunit_run
#print axioms zero_run
#print axioms modulus_one_run
#print axioms unit_run

end CVPRelease.KernelRAM

