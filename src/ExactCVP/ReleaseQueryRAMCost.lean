import ExactCVP.ReleaseQueryRAMFields

/-! # Temporary values are paid for by their producing instructions -/

namespace CVPRelease.QueryRAM

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add WellFormed)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun FitsTable TableAt)
open MatVec (Mat Vec)
open Spec (Basis)
open scoped Matrix
open LinftySVP.Algorithm.Structured.Named.Op (lower)

variable {W : Window} {s u : Memory} {m n p q r w k : ℕ} {e : ℤ}
  {X : Mat m n} {D : Mat n n} {A : Basis m n}

open LinftySVP.Algorithm (Instr instructionCost bits_add_bound bits_sub_bound bits_mul_bound
  bits_emod_bound step run_one)

variable {P : Program} {x y : State}

/-- This estimate counts a loaded value itself, even if a subsequent
instruction overwrites it without using it. -/
theorem exec_word (i : Instr) (pc a : ℕ) (s : Memory) :
    (i.exec pc s).2 a = s a ∨ bits ((i.exec pc s).2 a) ≤ instructionCost s i := by
  have write (d : ℕ) (z : ℤ) (cost : ℕ) (h : bits z ≤ cost) :
      s.update d z a = s a ∨ bits (s.update d z a) ≤ cost := by
    by_cases eq : a = d
    · subst a
      exact .inr (by simpa using h)
    · exact .inl (by simp [Finsupp.update_apply,eq])
  have work (x y : ℤ) :
      bits x + bits y ≤ (bits x+1)*(bits y+1) := by
    rw [Nat.add_mul, Nat.mul_add, one_mul, mul_one]
    omega
  cases i with
  | const d z =>
    apply write d z
    exact Nat.le_add_left ..
  | add d b c =>
    apply write d (s b + s c)
    apply (bits_add_bound _ _ (Nat.le_add_right ..) (Nat.le_add_left ..)).trans
    simp only [instructionCost, FasterSVP.RAM.Instr.cost, bits]
    omega
  | sub d b c =>
    apply write d (s b - s c)
    apply (bits_sub_bound _ _ (Nat.le_add_right ..) (Nat.le_add_left ..)).trans
    simp only [instructionCost, FasterSVP.RAM.Instr.cost, bits]
    omega
  | mul d b c =>
    apply write d (s b * s c)
    exact ((bits_mul_bound ..).trans (work ..)).trans (Nat.le_add_left ..)
  | ediv d b c =>
    apply write d (s b / s c)
    have h : bits (s b / s c) ≤ bits (s b) := Nat.size_le_size (Int.natAbs_ediv_le_natAbs ..)
    exact (h.trans ((Nat.le_add_right ..).trans (work (s b) (s c)))).trans (Nat.le_add_left ..)
  | emod d b c =>
    apply write d (s b % s c)
    exact ((bits_emod_bound ..).trans (work ..)).trans (Nat.le_add_left ..)
  | load d b =>
    apply write d (s (s b).toNat)
    exact Nat.le_add_left ..
  | store b c =>
    apply write (s b).toNat (s c)
    exact Nat.le_add_left ..
  | jmpPos | randBit | halt => exact .inl rfl

theorem step_word (hy : y ∈ (step P x).support) (a : ℕ) :
    x.time ≤ y.time ∧ (y.mem a = x.mem a ∨ x.time + bits (y.mem a) ≤ y.time) := by
  unfold step FasterSVP.RAM.step at hy
  split at hy
  · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
    exact ⟨le_rfl, .inl rfl⟩
  · split at hy
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
      exact ⟨le_rfl, .inl rfl⟩
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
      exact ⟨Nat.le_add_right .., .inl rfl⟩
    · rename_i d _
      obtain ⟨b,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
      refine ⟨Nat.le_add_right .., ?_⟩
      by_cases h : a = d
      · subst a
        right
        apply Nat.add_le_add_left
        have bit : bits (if b then (1 : ℤ) else 0) ≤ 1 := by cases b <;> decide
        simp only [FasterSVP.RAM.State.advance, Finsupp.update_apply, ite_true]
        exact bit.trans (Nat.le_add_right 1 (addressBits d))
      · left
        simp [FasterSVP.RAM.State.advance, Finsupp.update_apply, h]
    · rename_i i _ _ _
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
      exact ⟨Nat.le_add_right .., (exec_word i x.pc a x.mem).imp_right
        (fun h => Nat.add_le_add_left h _)⟩

theorem run_word (hy : y ∈ (run P k x).support) (a : ℕ) :
    x.time ≤ y.time ∧ (y.mem a = x.mem a ∨ x.time + bits (y.mem a) ≤ y.time) := by
  induction k generalizing y with
  | zero =>
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
    exact ⟨le_rfl, .inl rfl⟩
  | succ k ih =>
    rw [run_add, PMF.mem_support_bind_iff] at hy
    obtain ⟨v,hv,step⟩ := hy
    rw [run_one] at step
    obtain ⟨le₁, h₁⟩ := ih hv
    obtain ⟨le₂, h₂⟩ := step_word step a
    refine ⟨le₁.trans le₂, ?_⟩
    rcases h₂ with eq | cost
    · rw [eq]
      exact h₁.imp_right (fun h => h.trans le₂)
    · exact .inr ((Nat.add_le_add_right le₁ _).trans cost)

theorem prefix_word {j b : ℕ} {v : State} (law : run P k x = PMF.pure y)
    (time : y.time ≤ x.time + b) (hj : j ≤ k) (hv : v ∈ (run P j x).support) (a : ℕ) :
    v.time ≤ x.time+b ∧ (v.mem a = x.mem a ∨ bits (v.mem a) ≤ b) := by
  obtain ⟨z,hz⟩ := (run P (k-j) v).support_nonempty
  have last : z ∈ (run P k x).support := by
    rw [← Nat.add_sub_of_le hj, run_add, PMF.mem_support_bind_iff]
    exact ⟨v,hv,hz⟩
  rw [law, PMF.mem_support_pure_iff] at last
  subst z
  have le := (run_word hz a).1.trans time
  exact ⟨le, (run_word hv a).2.imp_right (fun h => by omega)⟩

#print axioms prefix_word

end CVPRelease.QueryRAM
