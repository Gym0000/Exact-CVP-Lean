import ExactCVP.ReleaseOrientForkHistory

/-! # Universal frames up to a specified supported return

A prefix of a variable-duration computation belongs to this return if
the return state can still be reached in the remaining steps. The test
is deterministic, so prepending it preserves this universal property.
-/

namespace CVPRelease.OrientFork

open LinftySVP.Algorithm (Memory Program State run bits addressBits)
open LinftySVP.Algorithm.Structured (At fragment SameOutside Op testState testState_pc transfer
  transfer_pc transfer_mem)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix writeTarget)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Parameters (Schedule hot)
open Spec (Basis Coeff)
open Edge (Fits RowAt TableAt ExactRun rowView)

variable {m n : ℕ}

open LinftySVP.Algorithm (run_add)
variable {P : Program} {s z y : State} {F j k : ℕ}

/-- Every prefix compatible with this particular physical endpoint.
Unlike a fixed global horizon, this makes no demand on an earlier
return after it has passed control to the caller. -/
structure Framed (P : Program) (F : ℕ) (s y : State) (k : ℕ) : Prop where
  physical : y ∈ (run P k s).support
  protect : ∀ i ≤ k, ∀ u ∈ (run P i s).support,
    y ∈ (run P (k-i) u).support → Keep F s.mem u.mem

theorem Framed.history (a : Framed P F s y k) : History P F s y k :=
  History.of_prefix a.physical a.protect

theorem Framed.before (h : Framed P F z y k) (path : run P j s = PMF.pure z)
    (pre : WritePrefix P s j low) : Framed P F s y (j+k) := by
  constructor
  · rw [run_add, path, PMF.pure_bind]
    exact h.physical
  intro i le u hu after
  by_cases early : i ≤ j
  · exact keep_low (pre.frame _ early _ hu) _
  have start := keep_low (pre.frame j le_rfl z (by rw [path, PMF.mem_support_pure_iff])) F
  have next : u ∈ (run P (i-j) z).support := by
    rw [show i = j+(i-j) by omega, run_add, path, PMF.pure_bind] at hu
    exact hu
  apply start.trans
  apply h.protect (i-j) (by omega) u next
  rw [show k-(i-j) = j+k-i by omega]
  exact after

/-- Separate the possibly random part (through the last stochastic
return) from the deterministic low-register continuation. A deterministic
sparse execution takes its checkpoint at the final state. -/
def Intervals (P : Program) (F : ℕ) (s y : State) (k : ℕ) : Prop :=
  ∃ j l z, k = j+l ∧ Framed P F s z j ∧
    run P l z = PMF.pure y ∧ WritePrefix P z l low

theorem Intervals.history (a : Intervals P F s y k) : History P F s y k := by
  obtain ⟨_, _, _, rfl, front, path, pre⟩ := a
  exact front.history.join (History.of_writes path pre fun _ h => keep_low h _)

theorem Intervals.deterministic {E : Finset ℕ} (path : run P k s = PMF.pure y)
    (pre : WritePrefix P s k E) (keep : ∀ u, SameOutside E s.mem u → Keep F s.mem u) :
    Intervals P F s y k := by
  refine ⟨k, 0, y, rfl, ⟨?_, ?_⟩, rfl, ?_⟩
  · rw [path, PMF.mem_support_pure_iff]
  · exact fun i hi u hu _ => keep _ (pre.frame i hi u hu)
  · intro i hi
    omega

/-- The caller bank and the read-only input area survive every compatible
prefix through the checkpoint and every supported step of the suffix. -/
theorem Intervals.all_prefixes (a : Intervals P F s y k) :
    ∃ j l z, k = j+l ∧ z ∈ (run P j s).support ∧ run P l z = PMF.pure y ∧
      (∀ i ≤ j, ∀ u ∈ (run P i s).support, z ∈ (run P (j-i) u).support →
        Keep F s.mem u.mem) ∧
      (∀ i ≤ l, ∀ u ∈ (run P i z).support, SameOutside low z.mem u.mem ∧
        Keep F s.mem u.mem) := by
  obtain ⟨j, l, z, eq, first, path, pre⟩ := a
  refine ⟨j, l, z, eq, first.physical, path, first.protect, ?_⟩
  intro i le u hu
  have fr := pre.frame i le u hu
  exact ⟨fr, first.history.keep.trans (keep_low fr _)⟩

#print axioms Framed.before
#print axioms Intervals.history
#print axioms Intervals.all_prefixes

end CVPRelease.OrientFork

