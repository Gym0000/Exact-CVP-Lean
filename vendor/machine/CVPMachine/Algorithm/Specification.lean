-- Adapted for the Lean 4.36 module system. See NOTICE.md.
module

public import CVPMachine.Algorithm.Model

@[expose] public section

/-!
The buffer ABI uses cell 0 for length and cells 1 through length for tagged
bits: 1 means false and 2 means true. In particular, false bits are not absent
sparse cells. Malformed buffers do not constitute outputs. All retained data,
including output buffers, must remain in machine memory until actually erased.
-/

noncomputable section

namespace CVPMachine.Algorithm

open scoped BigOperators

/-- Initial memory: a length header followed by nonzero tagged bit cells. -/
def loadBits (x : List Bool) : Memory :=
  Finsupp.single 0 (x.length : ℤ) +
    ∑ i : Fin x.length,
      Finsupp.single (1 + (i : ℕ)) (if x[i] then (2 : ℤ) else 1)

/-- A valid buffer stores every bit, including false, in a nonzero cell. -/
def WellFormedBuffer (m : Memory) : Prop :=
  0 ≤ m 0 ∧ ∀ i : Fin (m 0).toNat, m (1 + (i : ℕ)) = 1 ∨ m (1 + (i : ℕ)) = 2

/-- Semantic observation of the declared buffer, not a free machine instruction. -/
def readBits (m : Memory) : List Bool :=
  List.ofFn fun i : Fin (m 0).toNat => decide (m (1 + (i : ℕ)) = 2)

@[simp] theorem loadBits_header (x : List Bool) : loadBits x 0 = x.length := by
  simp [loadBits]

@[simp] theorem loadBits_bit (x : List Bool) (i : Fin x.length) :
    loadBits x (1 + (i : ℕ)) = if x[i] then (2 : ℤ) else 1 := by
  classical
  simp only [loadBits, Finsupp.add_apply, Finset.sum_apply']
  rw [Finsupp.single_eq_of_ne (by omega : 1 + (i : ℕ) ≠ 0), zero_add]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    apply Finsupp.single_eq_of_ne
    intro h
    apply hji
    apply Fin.ext
    omega
  · simp

theorem loadBits_wellFormed (x : List Bool) : WellFormedBuffer (loadBits x) := by
  constructor
  · simp
  · intro i
    have hi : (i : ℕ) < x.length := by simpa using i.isLt
    have h := loadBits_bit x ⟨i, hi⟩
    change loadBits x (1 + (i : ℕ)) = 1 ∨ loadBits x (1 + (i : ℕ)) = 2
    rw [h]
    split <;> simp

@[simp] theorem readBits_loadBits (x : List Bool) : readBits (loadBits x) = x := by
  apply List.ext_getElem
  · simp [readBits]
  · intro i hi hj
    have hix : i < x.length := by simpa [readBits] using hi
    simp only [readBits, List.getElem_ofFn]
    have h := loadBits_bit x ⟨i, hix⟩
    change decide (loadBits x (1 + i) = 2) = x[i]
    rw [h]
    cases x[i] <;> decide

/-- The output cannot hide an arbitrarily long string of zero bits in default
sparse cells: every declared bit occupies a distinct nonzero memory cell. -/
theorem buffer_length_le_space {m : Memory} (h : WellFormedBuffer m) :
    (m 0).toNat ≤ CVPMachine.RAM.space m := by
  classical
  let f : Fin (m 0).toNat → m.support := fun i =>
    ⟨1 + (i : ℕ), Finsupp.mem_support_iff.mpr (by
      rcases h.2 i with hi | hi <;> rw [hi] <;> norm_num)⟩
  have hf : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    have := congrArg Subtype.val hij
    change 1 + (i : ℕ) = 1 + (j : ℕ) at this
    omega
  have hc : (m 0).toNat ≤ m.support.card := by
    simpa using Fintype.card_le_of_injective f hf
  apply hc.trans
  change m.support.card ≤ m.support.sum (fun a =>
    CVPMachine.RAM.bitsN a + CVPMachine.RAM.bits (m a) + 1)
  calc
    m.support.card = ∑ _a ∈ m.support, (1 : ℕ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun _ _ => by omega

/-- The resource-bounded observation of the actual instruction semantics. -/
def execute (P : Program) (x : List Bool) (fuel : ℕ) : PMF State :=
  CVPMachine.RAM.run P fuel (CVPMachine.RAM.init (loadBits x))

/-- All finite executions, not just a high-probability good event, must obey this.
Fuel is a logical observation bound; reaching fuel without halting is not success. -/
def EveryExecution (P : Program) (x : List Bool) (fuel T S : ℕ)
    (Ok : Memory → Prop) : Prop :=
  ∀ s ∈ (execute P x fuel).support,
    s.halted = true ∧ s.time ≤ T ∧ s.peak ≤ S ∧ Ok s.mem

/-- The support formulation also applies to every concrete finite path. -/
theorem EveryExecution.on_execution {P : Program} {x : List Bool} {fuel T S : ℕ}
    {Ok : Memory → Prop} (h : EveryExecution P x fuel T S Ok) {s : State}
    (path : Execution P fuel (init (loadBits x)) s) :
    s.halted = true ∧ s.time ≤ T ∧ s.peak ≤ S ∧ Ok s.mem :=
  h s ((mem_support_run_iff_execution P fuel _ _).mpr path)

end CVPMachine.Algorithm
