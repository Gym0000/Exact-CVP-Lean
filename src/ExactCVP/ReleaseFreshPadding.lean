import ExactCVP.ReleaseStep
import ExactCVP.ReleaseAddress

/-!
# Charged fall-through padding of a compiler block

Each copy of `Compile.nop` is a real write. Even after the first copy
erases cell 239, later copies still advance the clock and program counter.
-/

noncomputable section
namespace CVPRelease.Fresh

open LinftySVP.Algorithm CVPRelease.Guest
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Algorithm.Structured (SameOutside)
open RSA.RAM.Lib.Compose

variable {H : Program} {s : State} {n : ℕ}

/-- The full host state after executing the padding, including peak space. -/
def padState (s : State) : ℕ → State
  | 0 => s
  | n + 1 => constState (padState s n) 239 0

theorem pad_pc (s : State) (n : ℕ) : (padState s n).pc = s.pc + n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

theorem pad_live (live : s.halted = false) (n : ℕ) : (padState s n).halted = false := by
  cases n
  · exact live
  · rfl

theorem pad_mem (s : State) (n : ℕ) :
    (padState s (n + 1)).mem = s.mem.update 239 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (padState s (n + 1)).mem.update 239 0 = _
    rw [ih, Finsupp.update_idem]

theorem pad_time (s : State) (n : ℕ) : (padState s n).time = s.time + 9 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (padState s n).time + 9 = _
    rw [ih, Nat.mul_succ, Nat.add_assoc]

/-- The entire distribution at every offset of a placed padding suffix. -/
theorem pad_run (pl : Placed H s.pc (List.replicate n Compile.nop))
    (live : s.halted = false) (k : ℕ) (hk : k ≤ n) :
    run H k s = PMF.pure (padState s k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have fetch : H[(padState s k).pc]? = some Compile.nop := by
      rw [pad_pc, pl k (by simpa using hk), List.getElem?_eq_getElem (by simpa using hk),
        List.getElem_replicate]
    rw [run_add, ih (by omega), PMF.pure_bind, run_one]
    exact step_const H _ 239 0 (pad_live live k) fetch

theorem pad_prefix (pl : Placed H s.pc (List.replicate n Compile.nop))
    (live : s.halted = false) : WritePrefix H s n {239} := by
  intro k hk t ht _ op fetch a hit
  rw [pad_run pl live k hk.le, PMF.mem_support_pure_iff] at ht
  subst t
  rw [pad_pc, pl k (by simpa using hk), List.getElem?_eq_getElem (by simpa using hk),
    List.getElem_replicate] at fetch
  obtain rfl := Option.some.inj fetch
  exact Finset.mem_singleton.mpr (Option.some.inj hit).symm

/-- In particular a caller can observe arbitrary initial contents of cell 239
at offset zero, and zero at every positive offset. -/
theorem pad_outside (s : State) (n : ℕ) : SameOutside {239} s.mem (padState s n).mem := by
  intro i hi
  cases n with
  | zero => rfl
  | succ n => rw [pad_mem, Finsupp.update_apply, ite_eq_right (Finset.notMem_singleton.mp hi)]

end CVPRelease.Fresh
