import ExactCVP.ReleaseOrientForkReturn

/-! # Prefix frames on variable-duration stochastic executions

A supported return has a chain of actual RAM steps. Every state along
that chain preserves the caller. The contract stops at the return of the
particular execution, so it places no restrictions on the caller's suffix.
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

open CVPRelease.Flow (Exit Segment)
open FlagImage (Stage)
open LinftySVP.Algorithm (run_add)
variable {F j k b c : ℕ} {P : Program} {s x y : State}

/-- A framed history of exactly k machine instructions. -/
inductive History (P : Program) (F : ℕ) : State → State → ℕ → Prop where
  | nil (s : State) : History P F s s 0
  | cons {s x y : State} {k : ℕ} (step : x ∈ (run P 1 s).support)
      (keep : Keep F s.mem x.mem) (tail : History P F x y k) : History P F s y (1+k)

theorem Keep.refl (F : ℕ) (s : Memory) : Keep F s s :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem Keep.cancel (f : Keep F s.mem x.mem) (g : Keep F s.mem y.mem) : Keep F x.mem y.mem :=
  ⟨fun i lo hi => (g.bank i lo hi).trans (f.bank i lo hi).symm,
    fun i lo hi => (g.high i lo hi).trans (f.high i lo hi).symm⟩

namespace History

theorem join (a : History P F s x j) (d : History P F x y k) : History P F s y (j+k) := by
  induction a with
  | nil => simpa using d
  | cons step kept _ ih => rw [Nat.add_assoc]; exact .cons step kept (ih d)

theorem keep (a : History P F s y k) : Keep F s.mem y.mem := by
  induction a with
  | nil => exact Keep.refl ..
  | cons _ kept _ ih => exact kept.trans ih

theorem supported (a : History P F s y k) : y ∈ (run P k s).support := by
  induction a with
  | nil => exact (PMF.mem_support_pure_iff ..).mpr rfl
  | cons step _ _ ih =>
    rw [run_add]
    exact (PMF.mem_support_bind_iff ..).mpr ⟨_, step, ih⟩

/-- The prefix and suffix share a physical intermediate state. -/
theorem split (a : History P F s y k) (hj : j ≤ k) :
    ∃ x, History P F s x j ∧ History P F x y (k-j) := by
  induction a generalizing j with
  | nil =>
    obtain rfl := Nat.eq_zero_of_le_zero hj
    exact ⟨_, .nil _, .nil _⟩
  | @cons s x y k step kept tail ih =>
    cases j with
    | zero => exact ⟨_, .nil _, .cons step kept tail⟩
    | succ j =>
      obtain ⟨v, first, last⟩ := ih (j := j) (by omega)
      rw [show 1+k-(j+1) = k-j by omega, Nat.add_comm j 1]
      exact ⟨v, .cons step kept first, last⟩

/-- A sufficient interface for another implementer. It only concerns
prefixes which can lead to the specified exit in the remaining time. -/
theorem of_prefix (hy : y ∈ (run P k s).support)
    (frame : ∀ i ≤ k, ∀ u ∈ (run P i s).support,
      y ∈ (run P (k-i) u).support → Keep F s.mem u.mem) : History P F s y k := by
  induction k generalizing s with
  | zero =>
    obtain rfl : y = s := (PMF.mem_support_pure_iff ..).mp hy
    exact .nil _
  | succ k ih =>
    rw [Nat.add_comm, run_add] at hy
    obtain ⟨x, step, tail⟩ := (PMF.mem_support_bind_iff ..).mp hy
    have first := frame 1 (by omega) x step (by simpa using tail)
    rw [Nat.add_comm]
    refine .cons step first (ih tail ?_)
    intro j le u hu endPath
    apply first.cancel
    apply frame (1+j) (by omega) u
    · rw [run_add]
      exact (PMF.mem_support_bind_iff ..).mpr ⟨x, step, hu⟩
    · rw [show k+1-(1+j) = k-j by omega]
      exact endPath

theorem of_writes {E : Finset ℕ} (eq : run P k s = PMF.pure y) (pre : WritePrefix P s k E)
    (keep : ∀ u, SameOutside E s.mem u → Keep F s.mem u) : History P F s y k :=
  of_prefix (by rw [eq, PMF.mem_support_pure_iff]) fun i hi u hu _ => keep _ (pre.frame i hi u hu)

end History

variable {α β : Type} {μ : PMF (Exit α)} {p : PMF α} {post : α → State → Prop}
  {after : β → State → Prop}

/-- Record the exact number of ticks in a deterministic prefix. -/
theorem before (h : Stage P x c p post μ) (path : run P j s = PMF.pure x)
    (ticks : j ≤ b) (time : x.time ≤ s.time+b) :
    Stage P s (b+c) p post (μ.map (Exit.after j)) := by
  refine ⟨(h.segment.prepend path).weaken (Nat.add_le_add_right ticks _), ?_, ?_⟩
  · rw [PMF.map_comp]; exact h.law
  · intro u hu
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).mp hu
    obtain ⟨out, le⟩ := h.post _ hz
    exact ⟨out, (le.trans (Nat.add_le_add_right time _)).trans_eq (Nat.add_assoc ..)⟩

/-- Deterministic continuation with a duration chosen by the actual
stochastic exit. This preserves the joint state, value and tick law. -/
theorem append_map (h : Stage P s b p post μ) (f : α → β) (g : Exit α → Exit β)
    (ok : ∀ z ∈ μ.support, ∃ k ≤ c, (g z).ticks = z.ticks+k ∧
      run P k z.state = PMF.pure (g z).state ∧ (g z).value = f z.value ∧
      after (g z).value (g z).state ∧ (g z).state.time ≤ z.state.time+c) :
    Stage P s (b+c) (p.map f) after (μ.map g) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro u hu
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).mp hu
    obtain ⟨_, le, eq, _⟩ := ok z hz
    rw [eq]
    exact Nat.add_le_add (h.segment.bounded z hz) le
  · intro u hu
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).mp hu
    obtain ⟨_, _, eq, path, _⟩ := ok z hz
    rw [eq, run_add]
    exact (PMF.mem_support_bind_iff ..).mpr
      ⟨z.state, h.segment.physical z hz, by rw [path, PMF.mem_support_pure_iff]⟩
  · intro N hn
    rw [h.segment.resume N (by omega), PMF.bind_map]
    apply Flow.bind_on
    intro z hz
    obtain ⟨k, le, eq, path, _⟩ := ok z hz
    have := h.segment.bounded _ hz
    change run P (N-z.ticks) z.state = run P (N-(g z).ticks) (g z).state
    rw [eq, show N-z.ticks = k+(N-(z.ticks+k)) by omega, run_add, path, PMF.pure_bind]
  · rw [← h.law, PMF.map_comp, PMF.map_comp]
    rw [PMF.map, PMF.map]
    apply Flow.bind_on
    intro z hz
    obtain ⟨_, _, _, _, e, _⟩ := ok z hz
    exact congrArg PMF.pure e
  · intro u hu
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).mp hu
    obtain ⟨_, _, _, _, _, out, le⟩ := ok z hz
    exact ⟨out, (le.trans (Nat.add_le_add_right (h.post _ hz).2 _)).trans_eq (Nat.add_assoc ..)⟩

#print axioms History.of_prefix
#print axioms History.split
#print axioms before
#print axioms append_map

end CVPRelease.OrientFork

