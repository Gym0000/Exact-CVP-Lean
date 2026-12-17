import ExactCVP.ReleaseCutGramAccess

/-!
# Sparse storage throughout the placed calculation

Old scratch can be arbitrarily large. At each prefix, a cell either
still has its entry value or fits the result width. Only the output
array and seventeen low cells can change.
-/

namespace CVPRelease.CutGram

open LinftySVP.Algorithm (Memory State Program Instr run run_add run_one step bits addressBits space
  bits_add_bound bits_sub_bound bits_emod_bound)
open LinftySVP.Algorithm.Structured (At)
open LinftySVP.Layered.Main (Window)
open LinftySVP.Layered.Main.Impl.Kit (width_mono)
open LinftySVP.WordRAM.Compiler (InstructionBounds)
open RSA.RAM.Lib (rg)
open RSA.RAM.Lib.Compose (mem_rg)
open GramCore (Column Data)
open GramRAM
open Chunks (indirect)

variable {s z v : State} {P : Program} {W : Window} {b d hi j : ℕ}

private theorem update_width (m : Memory) (a r : ℕ) (z : ℤ) (fit : bits z ≤ b) :
    (m.update r z) a = m a ∨ bits ((m.update r z) a) ≤ b := by
  by_cases h : a = r
  · exact .inr (by simpa [h] using fit)
  · exact .inl (by simp [Finsupp.update_apply, h])

private theorem exec_width {i : Instr} {m : Memory} (pc a : ℕ) (pos : 0 < d) (le : b ≤ d)
    (bound : InstructionBounds hi d m i) (word : FitsAccess b (indirect m (some i))) :
    (i.exec pc m).2 a = m a ∨ bits ((i.exec pc m).2 a) ≤ 2*d := by
  cases i with
  | const r x => exact update_width _ _ r x (bound.2.trans (by omega))
  | add r l u =>
    exact update_width _ _ r _
      ((bits_add_bound _ _ bound.2.2.2.1 bound.2.2.2.2).trans (by omega))
  | sub r l u =>
    exact update_width _ _ r _
      ((bits_sub_bound _ _ bound.2.2.2.1 bound.2.2.2.2).trans (by omega))
  | mul r l u => exact update_width _ _ r _ (product_bits bound.2.2.2.1 bound.2.2.2.2)
  | ediv r l u =>
    have div : bits (m l / m u) ≤ bits (m l) := Nat.size_le_size (Int.natAbs_ediv_le_natAbs ..)
    exact update_width _ _ r _ ((div.trans bound.2.2.2.1).trans (by omega))
  | emod r l u =>
    have sum := Nat.add_le_add bound.2.2.2.1 bound.2.2.2.2
    exact update_width _ _ r _ ((bits_emod_bound _ _).trans (sum.trans (by omega)))
  | load r l => exact update_width _ _ r (m (m l).toNat) (Nat.le_trans word (by omega))
  | store l r => exact update_width _ _ (m l).toNat (m r) (Nat.le_trans word (by omega))
  | jmpPos | randBit | halt => exact .inl rfl

private theorem step_width (pos : 0 < d) (le : b ≤ d)
    (bound : ∀ i, P[s.pc]? = some i → InstructionBounds hi d s.mem i)
    (word : FitsAccess b (indirect s.mem P[s.pc]?)) (hv : v ∈ (step P s).support) (a : ℕ) :
    v.mem a = s.mem a ∨ bits (v.mem a) ≤ 2*d := by
  unfold step FasterSVP.RAM.step at hv
  split at hv
  · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hv
    exact .inl rfl
  · split at hv
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hv
      exact .inl rfl
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp hv
      exact .inl rfl
    · rename_i r _
      obtain ⟨c, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hv
      have bit : bits (if c then (1 : ℤ) else 0) ≤ 1 := by cases c <;> decide
      exact update_width s.mem a r _ (bit.trans (by omega))
    · rename_i i _ _ fetch
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hv
      rw [fetch] at word
      exact exec_width s.pc a pos le (bound i fetch) word

variable {p q m n k w : ℕ} {A : Data m n} {t : Column m}

/-- The write set contains eight arithmetic temporaries, seven writable
descriptors, the accumulator, the control cell and the entire output. -/
theorem writes_card (hp : 257 < p) : (writes p m n).card = (n+1)*m+17 := by
  have disj : Disjoint stageLocal (rg p ((n+1)*m)) := by
    apply Finset.disjoint_left.mpr
    intro a h g
    rw [mem_stageLocal] at h
    rw [mem_rg] at g
    omega
  have newReg : 217 ∉ fullWrites p m n := by
    rw [fullWrites, stageWrites, Finset.mem_union, mem_stageLocal, mem_rg]
    omega
  rw [writes, Finset.card_insert_of_notMem newReg, fullWrites, stageWrites,
    Finset.card_union_of_disjoint disj, show stageLocal.card = 16 by decide]
  simp [rg]
  omega

/-- An executable bound on the extra sparse storage, including the
address and the overhead bit at each possibly changed cell. -/
def extraSpace (W : Window) (L m n : ℕ) :=
  let d := W.width + DenomRAM.addrLen (max W.hi L) + 2
  ((n+1)*m+17) * (DenomRAM.addrLen W.hi + 2*d + 1)

theorem extraSpace_eq (W : Window) (L m n : ℕ) :
    extraSpace W L m n = ((n+1)*m+17) * (addressBits W.hi + 2*(W.env L).width + 1) := by
  simp only [extraSpace, DenomRAM.addrLen_eq, Window.env]

/-- Every changed word at a supported prefix has at most twice the
operand width. The factor of two allows a full unreduced product. -/
theorem Execution.changed (h : Execution W P s z p q w A t k)
    (transfers : Transfers (W.env 0).width cutText s.mem (ticks m n k))
    (live : s.halted = false) (here : At P s.pc (cutProgram s.pc))
    (hj : j ≤ ticks m n k) (hv : v ∈ (run P j s).support) (a : ℕ) :
    v.mem a = s.mem a ∨ bits (v.mem a) ≤ 2*(W.env (s.pc+86)).width := by
  induction j generalizing v with
  | zero =>
    obtain rfl : v = s := (PMF.mem_support_pure_iff _ _).mp hv
    exact .inl rfl
  | succ j ih =>
    rw [run_add] at hv
    obtain ⟨u, hu, stepTo⟩ := (PMF.mem_support_bind_iff _ _ _).mp hv
    rw [run_one] at stepTo
    have ok := (h.frames j (by omega) u hu).1
    have bound := h.bounds j hj u hu ok
    have word := transfers.at_tick live here hj hu
    have pos : 0 < (W.env (s.pc+86)).width := by simp [Window.env]
    rcases step_width pos (width_mono W _) bound word stepTo a with same | small
    · rw [same]
      exact ih (by omega) hu
    · exact .inr small

/-- No hypothesis on the incoming peak counter or on old scratch values. -/
theorem Execution.sparse (h : Execution W P s z p q w A t k)
    (lay : GramLayout W p q m n)
    (transfers : Transfers (W.env 0).width cutText s.mem (ticks m n k))
    (live : s.halted = false) (here : At P s.pc (cutProgram s.pc))
    (hj : j ≤ ticks m n k) (hv : v ∈ (run P j s).support) :
    space v.mem ≤ space s.mem + extraSpace W (s.pc+86) m n ∧
    v.peak ≤ max s.peak (space s.mem + extraSpace W (s.pc+86) m n) := by
  have cap : ∀ a ∈ writes p m n, a ≤ W.hi := by
    intro a ha
    have := lay.room
    have := lay.pEnd
    rw [mem_writes] at ha
    omega
  have current {i : ℕ} (hi : i ≤ ticks m n k) {u : State} (hu : u ∈ (run P i s).support) :
      space u.mem ≤ space s.mem + extraSpace W (s.pc+86) m n := by
    rw [extraSpace_eq, ← writes_card (m := m) (n := n) lay.pLow]
    exact DenomRAM.space_frame (h.frames i hi u hu).2.1 cap (h.changed transfers live here hi hu)
  refine ⟨current hj hv, ?_⟩
  induction j generalizing v with
  | zero =>
    obtain rfl : v = s := (PMF.mem_support_pure_iff _ _).mp hv
    exact le_max_left ..
  | succ j ih =>
    have sp := current hj hv
    rw [run_add] at hv
    obtain ⟨u, hu, stepTo⟩ := (PMF.mem_support_bind_iff _ _ _).mp hv
    rw [run_one] at stepTo
    exact (DenomRAM.step_peak stepTo).trans (max_le (ih (by omega) hu)
      (sp.trans (le_max_right ..)))

#print axioms writes_card
#print axioms extraSpace
#print axioms extraSpace_eq
#print axioms Execution.changed
#print axioms Execution.sparse
end CVPRelease.CutGram
