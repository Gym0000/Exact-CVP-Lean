import ExactCVP.ReleaseCorrFrameReplay

/-! # No access to the gap and invariance of the exact elapsed time -/

namespace CVPRelease.CorrFrame

open LinftySVP.Algorithm (State Program run bits)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Layered (AtSteps)
open CVPBase.Distance.Rows (Layout)
open Correction (caller count Ready price width addressLength)
open CVP.ResidentPack (coeffWidth)

variable {m n base cp up cap k D g v A : ℕ} {l : Layout}
    {B : Matrix (Fin m) (Fin n) ℚ} {t : Fin m → ℚ} {c : Fin n → ℤ}
    {us : List (Fin n → ℤ)} {P : Program} {s s' z : State}

namespace Framed

variable (r : Framed P s B t c us l base cp up cap k z D g v A)
include r

/-- No instruction of the given execution even reads a gap word.
Only the comparison run uses wide words. Its costs come from the
original caller theorem and its no-store fact comes from the PC proof. -/
theorem avoids (place : At P s.pc (caller s.pc))
    (h : Ready B t c us l base cp up s.mem) (room : base+count us+9 < l.coeff)
    (reg : s.mem 28 = ↑cap) : AtSteps P k s (Avoids base) := by
  let W := 4 * price (width m n cap (Spec.cvpBits B t).length (coeffWidth c us)
    (addressLength s.pc m n (count us) l cp up))
  obtain ⟨u, huge, same⟩ := overlay s.mem (Finset.Ico 30 base) (fun _ => ↑(2^W : ℕ))
  let alt : State := { s with mem := u }
  have live := (r.during (Nat.zero_le k) (y := s) ((PMF.mem_support_pure_iff s s).mpr rfl)).1
  have arg : alt.mem 28 = ↑cap := (same 28 (by simp)).trans reg
  obtain ⟨j, y, big⟩ := run_caller (s := alt) place live (ready_gap h same) room arg
  have large (i : ℕ) (hi : i ∈ Finset.Ico 30 base) : W < bits (u i) := by
    rw [huge i hi]
    change W < (2^W : ℕ).size
    exact lt_of_not_ge (fun le => (Nat.lt_irrefl _) (Nat.size_le.mp le))
  obtain ⟨pair, miss⟩ := big.replay (s' := s) place (big.avoids_of_wide place large)
    rfl live (fun i hi => (same i hi).symm)
  have eq := big.duration_eq place r rfl pair
  exact eq ▸ miss

/-- Simultaneous arbitrary changes throughout the gap preserve the exact
duration, charged elapsed time, PC and all words outside it, prefix by
prefix. The two sparse peaks are separately charged by the two executions. -/
theorem perturb (place : At P s.pc (caller s.pc))
    (h : Ready B t c us l base cp up s.mem) (room : base+count us+9 < l.coeff)
    (reg : s.mem 28 = ↑cap) (pc : s'.pc = s.pc) (live : s'.halted = false)
    (edit : SameOutside (Finset.Ico 30 base) s.mem s'.mem) :
    ∃ z', Call P s' B t c us l base cp up cap k z' ∧ Replay P s s' base k ∧
      AtSteps P k s' (Avoids base) ∧ z'.time - s'.time = z.time - s.time ∧
      SameOutside (Finset.Ico 30 base) z.mem z'.mem := by
  have place' : At P s'.pc (caller s'.pc) := by rw [pc]; exact place
  obtain ⟨j, y, other⟩ := run_caller place' live (ready_gap h edit) room
    ((edit 28 (by simp)).trans reg)
  obtain ⟨pair, miss⟩ := r.replay place (r.avoids place h room reg) pc live edit
  have eq := r.duration_eq place other pc pair
  subst j
  obtain ⟨x, y', hx, hy, _, _, time, data⟩ := pair k le_rfl
  obtain rfl := Correction.pure_eq (hx.symm.trans r.law)
  obtain rfl := Correction.pure_eq (hy.symm.trans other.law)
  exact ⟨_, other, pair, miss, by omega, data⟩

end Framed

/-- Public entry also exposing non-access at every proper prefix. -/
theorem run_isolated (place : At P s.pc (caller s.pc)) (live : s.halted = false)
    (h : Ready B t c us l base cp up s.mem) (room : base+count us+9 < l.coeff)
    (reg : s.mem 28 = ↑cap) :
    ∃ k z, Call P s B t c us l base cp up cap k z ∧ AtSteps P k s (Avoids base) := by
  obtain ⟨k, z, r⟩ := run_caller place live h room reg
  exact ⟨k, z, r, r.avoids place h room reg⟩

end CVPRelease.CorrFrame

#print axioms CVPRelease.CorrFrame.Framed.avoids
#print axioms CVPRelease.CorrFrame.Framed.perturb
#print axioms CVPRelease.CorrFrame.run_isolated
