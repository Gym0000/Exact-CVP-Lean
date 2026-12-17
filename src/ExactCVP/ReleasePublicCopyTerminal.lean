import ExactCVP.ReleasePublicCopyJoint

/-!
# From a random live prefix to a charged public terminal distribution

There are two entry contracts. One starts with an encoded buffer. The other
only asks for the status and the resident coefficient array on success.
Each quantifies over every supported path, including failures.
-/

namespace CVPRelease.PublicCopy

open LinftySVP.Algorithm (Program State Memory run bits addressBits loadBits init WellFormed)
open LinftySVP.Algorithm.Structured (At SameOutside fragment)
open LinftySVP.Layered.Main (Text lowered Window ctl)
open RSA.RAM.Lib (rg)
open RSA.RAM.Lib.Compose (Runs)
open RSA.RAM.Lib.Build (Trace)
open RSA.Machine.Primitives

open CVPRelease.Flow
open scoped ENNReal

variable {H : Program} {s : State} {b k n m : ℕ} {μ ν : PMF (Return n)}
  {duration : Reply n → ℕ} {B : Spec.Basis m n} {t : Fin m → ℚ}

theorem writeback_injective : Function.Injective (Assembly.writeback (n := n)) := by
  rintro (_ | x) (_ | y) eq
  · rfl
  · exact (Wire.answer_ne_failure y eq.symm).elim
  · exact (Wire.answer_ne_failure x eq).elim
  · exact congrArg some (Wire.answer_injective eq)

/-- An exact event law for the physical memory, including the failure event.
It does not require a lower bound on the probability of any answer. -/
theorem Joint.observation_mass (h : Joint H s b duration μ ν) (hk : b+1 ≤ k)
    (good : Set (Reply n)) :
    (LinftySVP.Algorithm.run H k s).toOuterMeasure
        {z | ∃ y ∈ good, Spec.Stores z.mem (Assembly.writeback y)} =
      μ.toOuterMeasure {x | x.value ∈ good} := by
  rw [h.law hk, PMF.toOuterMeasure_map_apply, ← h.mass good]
  apply PMF.toOuterMeasure_apply_eq_of_inter_support_eq
  ext z
  constructor
  · rintro ⟨⟨y, hy, out⟩, hz⟩
    have eq : y = z.value :=
      writeback_injective (Wire.stores_unique out (h.allPaths z hz).2.2)
    exact ⟨show z.value ∈ good from eq ▸ hy, hz⟩
  · rintro ⟨good', hz⟩
    exact ⟨⟨z.value, good', (h.allPaths z hz).2.2⟩, hz⟩

/-- Instruction counts exclude the halt, which is uniform and charged separately. -/
noncomputable def copyDuration (y : Reply n) := ticks (Assembly.writeback y).length
noncomputable def writeDuration (y : Reply n) := encodeTicks y + copyDuration y

/-- The remaining charge is checked against the actual clock at the cut. -/
def Buffered (H : Program) (b : ℕ) (x : Return n) : Prop :=
  x.state.halted = false ∧ At H x.state.pc (code x.state.pc) ∧
  ∃ p : ℕ, 257 < p ∧ (Assembly.writeback x.value).length+1 ≤ p ∧
    x.state.mem 204 = (p : ℤ) ∧
    Spec.Stores (OutStream.bufferView p x.state.mem) (Assembly.writeback x.value) ∧
    x.state.time + budget p x.state.pc (Assembly.writeback x.value).length ≤ b

/-- A single shared conditional writeback, from the physical register interface.
The budget and layout may vary with the prior execution. -/
def ArrayEntry (H : Program) (b : ℕ) (x : Return n) : Prop :=
  x.state.halted = false ∧ At H x.state.pc (writebackCode x.state.pc) ∧
  ∃ (w : Window) (p : ℕ), Ready w x.state.mem p x.value ∧
    x.state.time + totalBudget w x.state.pc choose (encodeTicks x.value) p
      (Assembly.writeback x.value).length ≤ b

theorem buffered_joint (start : Segment H s (b+1) μ)
    (all : ∀ x ∈ μ.support, Buffered H b x) : ∃ ν, Joint H s b copyDuration μ ν := by
  apply joint_of_ends start
  intro x hx
  obtain ⟨live, here, p, above, sep, ptr, src, time⟩ := all x hx
  obtain ⟨z, h⟩ := copy_placed above sep ptr src live here
  exact ⟨z, live, _, _, _, h.toHalted, fuel_le_budget .., time⟩

theorem writeback_joint (start : Segment H s (b+1) μ)
    (all : ∀ x ∈ μ.support, ArrayEntry H b x) : ∃ ν, Joint H s b writeDuration μ ν := by
  apply joint_of_ends start
  intro x hx
  obtain ⟨live, here, w, p, ready, time⟩ := all x hx
  obtain ⟨z, h⟩ := writeback_placed ready live here
  exact ⟨z, live, _, _, _, h.toHalted, fuel_le_total .., time⟩

/-- The probabilistic premise belongs entirely to the upstream computation. -/
def NearestMass (B : Spec.Basis m n) (t : Fin m → ℚ) (μ : PMF (Return n)) : Prop :=
  (2:ℝ≥0∞)/3 ≤ μ.toOuterMeasure {x | ∃ z, x.value = some z ∧ Spec.Nearest B t z}

theorem Joint.terminal
    (h : Joint H (init (loadBits (Spec.cvpBits B t))) b duration μ ν)
    (good : NearestMass B t μ) : Assembly.Terminal H B t b ν := by
  refine ⟨h.run, h.allPaths, ?_⟩
  exact good.trans (h.mass {y | ∃ z, y = some z ∧ Spec.Nearest B t z}).symm.le

/-- Time and sparse peak are paid on the very execution used for correctness. -/
structure Charged (H : Program) (B : Spec.Basis m n) (t : Fin m → ℚ) (b : ℕ)
    (duration : Reply n → ℕ) (μ ν : PMF (Return n)) : Prop where
  joint : Joint H (init (loadBits (Spec.cvpBits B t))) b duration μ ν
  terminal : Assembly.Terminal H B t b ν
  trial : Spec.Trial H (Spec.cvpBits B t) (3*((Spec.cvpBits B t).length+1)^2 + (b+b))
    (Spec.CVPOutput n) (fun u => ∃ z, Spec.Stores u (Spec.answer z) ∧ Spec.Nearest B t z)

theorem Joint.charged
    (h : Joint H (init (loadBits (Spec.cvpBits B t))) b duration μ ν)
    (good : NearestMass B t μ) : Charged H B t b duration μ ν :=
  ⟨h, h.terminal good, (h.terminal good).charged⟩

theorem buffered_terminal (start : Segment H (init (loadBits (Spec.cvpBits B t))) (b+1) μ)
    (all : ∀ x ∈ μ.support, Buffered H b x) (good : NearestMass B t μ) :
    ∃ ν, Charged H B t b copyDuration μ ν := by
  obtain ⟨ν, h⟩ := buffered_joint start all
  exact ⟨ν, h.charged good⟩

/-- No premise asks the caller for an encoded reply, a terminal run, or a
post-writeback probability bound. In particular the array case does not
assume the existence of any fresh memory. -/
theorem writeback_terminal (start : Segment H (init (loadBits (Spec.cvpBits B t))) (b+1) μ)
    (all : ∀ x ∈ μ.support, ArrayEntry H b x) (good : NearestMass B t μ) :
    ∃ ν, Charged H B t b writeDuration μ ν := by
  obtain ⟨ν, h⟩ := writeback_joint start all
  exact ⟨ν, h.charged good⟩

end CVPRelease.PublicCopy

#print axioms CVPRelease.PublicCopy.Joint.observation_mass
#print axioms CVPRelease.PublicCopy.writeback_joint
#print axioms CVPRelease.PublicCopy.buffered_terminal
#print axioms CVPRelease.PublicCopy.writeback_terminal
