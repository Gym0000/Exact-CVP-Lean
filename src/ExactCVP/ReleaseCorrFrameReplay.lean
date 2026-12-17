import ExactCVP.ReleaseCorrFrameInside

/-!
# Replay after replacement of the entire gap

The two memories can have different sparse sizes and the peaks can differ.
Each real instruction has the same operands and incurs the same time cost.
-/

namespace CVPRelease.CorrFrame

open LinftySVP.Algorithm (Memory State Instr Program run instructionCost deterministicState)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Layered (memoryAddresses AtSteps)
open CVPBase.Distance.Rows (Layout)
open Correction (caller)

variable {base j k : ℕ} {P : Program} {s z s' z' : State}

/-- Equal control flow, equal elapsed time and agreement off the gap.
The duration includes the final state immediately before host resumption. -/
def Replay (P : Program) (s s' : State) (base k : ℕ) : Prop :=
  ∀ j ≤ k, ∃ x y : State, run P j s = PMF.pure x ∧ run P j s' = PMF.pure y ∧
    y.halted = false ∧ y.pc = x.pc ∧ y.time + s.time = x.time + s'.time ∧
    SameOutside (Finset.Ico 30 base) x.mem y.mem

private theorem agree {u v : Memory} {i : Instr} (pc : ℕ)
    (safe : Avoids base u i) (same : SameOutside (Finset.Ico 30 base) u v) :
    Avoids base v i ∧ (i.exec pc v).1 = (i.exec pc u).1 ∧
      instructionCost v i = instructionCost u i ∧
      SameOutside (Finset.Ico 30 base) (i.exec pc u).2 (i.exec pc v).2 := by
  have read (a : ℕ) (ha : a ∈ memoryAddresses u i) : v a = u a :=
    same a (safe a ha)
  have eq : memoryAddresses v i = memoryAddresses u i := by
    cases i <;> first | rfl | (simp [memoryAddresses] at read; simp [memoryAddresses, read])
  have miss : Avoids base v i := by unfold Avoids; rw [eq]; exact safe
  refine ⟨miss, ?_⟩
  cases i <;> simp [memoryAddresses] at read <;>
    simp only [FasterSVP.RAM.Instr.exec, instructionCost, FasterSVP.RAM.Instr.cost, read, true_and]
  all_goals
    intro a ha
    simp only [Finsupp.update_apply, same a ha]

private theorem next_step {x : State} {i : Instr}
    (path : run P j s = PMF.pure x) (live : x.halted = false)
    (get : P[x.pc]? = some i) (nh : i ≠ .halt) (nr : ∀ d, i ≠ .randBit d) :
    run P (j+1) s = PMF.pure (deterministicState x i) := by
  rw [Input.continue_run path, LinftySVP.Algorithm.run_one,
    LinftySVP.Algorithm.step_deterministic P x i live get nh nr]

variable {m n cp up cap D g v A : ℕ} {l : Layout}
    {B : Matrix (Fin m) (Fin n) ℚ} {t : Fin m → ℚ} {c : Fin n → ℤ}
    {us : List (Fin n → ℤ)}

namespace Framed

variable (r : Framed P s B t c us l base cp up cap k z D g v A)
include r

/-- Run the same prefix from a memory changed only in the gap.
The second state may have arbitrary time and peak counters. -/
theorem replay (place : At P s.pc (caller s.pc)) (miss : AtSteps P k s (Avoids base))
    (pc : s'.pc = s.pc) (live : s'.halted = false)
    (edit : SameOutside (Finset.Ico 30 base) s.mem s'.mem) :
    Replay P s s' base k ∧ AtSteps P k s' (Avoids base) := by
  have pair : Replay P s s' base k := by
    intro j le
    induction j with
    | zero => exact ⟨s, s', rfl, rfl, live, pc, Nat.add_comm .., edit⟩
    | succ j ih =>
      obtain ⟨x, y, hx, hy, go, pos, time, same⟩ := ih (by omega)
      have supp : x ∈ (run P j s).support := by rw [hx]; simp
      have running := (r.inside place j le x supp).2.2
      obtain ⟨i, get, _, nh, nr⟩ := r.fetch place le supp
      have get' : P[y.pc]? = some i := by rw [pos, get]
      obtain ⟨_, pc', cost, mem⟩ := agree x.pc (miss j le x supp running i get) same
      refine ⟨_, _, next_step hx running get nh nr, next_step hy go get' nh nr, rfl, ?_, ?_, ?_⟩
      · change (i.exec y.pc y.mem).1 = _
        rw [pos]; exact pc'
      · change y.time + instructionCost y.mem i + s.time =
          x.time + instructionCost x.mem i + s'.time
        omega
      · change SameOutside _ _ (i.exec y.pc y.mem).2
        rw [pos]; exact mem
  refine ⟨pair, ?_⟩
  intro j hj y hy _ i get
  obtain ⟨x, y', hx, hy', _, pos, _, same⟩ := pair j hj.le
  rw [hy', PMF.mem_support_pure_iff] at hy
  subst y'
  rw [pos] at get
  have supp : x ∈ (run P j s).support := by rw [hx]; simp
  have running := (r.inside place j hj x supp).2.2
  exact (agree x.pc (miss j hj x supp running i get) same).1

/-- A replay cannot return earlier or later than another certified call.
In both runs the exit PC is outside every proper prefix. -/
theorem duration_eq {k' D' g' v' A' : ℕ} (place : At P s.pc (caller s.pc))
    (other : Framed P s' B t c us l base cp up cap k' z' D' g' v' A')
    (pc : s'.pc = s.pc) (pair : Replay P s s' base k) : k = k' := by
  have place' : At P s'.pc (caller s'.pc) := by rw [pc]; exact place
  rcases lt_trichotomy k k' with lt | eq | gt
  · obtain ⟨x, y, hx, hy, _, pos, _⟩ := pair k le_rfl
    have ex := Correction.pure_eq (hx.symm.trans r.law)
    have := (other.inside place' k lt y (by rw [hy]; simp)).2.1
    rw [ex, r.pc] at pos
    omega
  · exact eq
  · obtain ⟨x, y, hx, hy, _, pos, _⟩ := pair k' gt.le
    have ey := Correction.pure_eq (hy.symm.trans other.law)
    have := (r.inside place k' gt x (by rw [hx]; simp)).2.1
    rw [ey, other.pc] at pos
    omega

end Framed
end CVPRelease.CorrFrame

#print axioms CVPRelease.CorrFrame.Framed.replay
#print axioms CVPRelease.CorrFrame.Framed.duration_eq
