import ExactCVP.ReleaseStep
import ReleaseSpec

/-!
# Coupling a stand-alone trial to its live return in the host

The theorem uses the local one-instruction proof. The caller still has to
establish the input image and physically recover the output. Logical time
and the actual host time are not identified.
-/
noncomputable section
namespace CVPRelease.Invoke
open LinftySVP.Algorithm CVPRelease.Guest CVPRelease.Flow CVPRelease.Simulation
open scoped ENNReal

variable {H G : Program} {base F T : ℕ} {s : State} {x : List Bool} {xs : List ℕ}
    {total correct : Memory → Prop}

def allowance (F base n T : ℕ) (xs : List ℕ) : ℕ :=
  logBits F xs + 64*T + (T+1)*price F base n (xs.length+(T+1))

structure Entry (F base : ℕ) (s : State) (x : List Bool) (xs : List ℕ) : Prop where
  high : 257 ≤ F
  live : s.halted = false
  pc : s.pc = base
  well : WellFormed s
  regs : Regs F xs.length s.mem
  image : Image F (loadBits x) xs s.mem

theorem Entry.inv (h : Entry F base s x xs) (G : Program) :
    Inv G base F ⟨init (loadBits x), xs⟩ s := by
  refine ⟨h.high,h.live,?_,h.regs,h.image⟩
  simp [Mark.pc, init, FasterSVP.RAM.init, location, boundary, h.pc]

structure Contract (H G : Program) (F base : ℕ) (s : State) (x : List Bool)
    (xs : List ℕ) (T : ℕ) (total : Memory → Prop) (μ : PMF (Exit Mark)) : Prop where
  physical : Segment H s (stride*(T+1)) μ
  exactLaw : μ.map result = execute G x (T+1)
  returned : ∀ y ∈ μ.support,
    y.state.pc = boundary base G.length ∧ y.state.halted = false ∧
    y.value.guest.halted = true ∧ y.value.guest.time ≤ T ∧ y.value.guest.peak ≤ T ∧
    total y.value.guest.mem ∧
    Regs F y.value.journal.length y.state.mem ∧
    Image F y.value.guest.mem y.value.journal y.state.mem ∧
    Frame F s.mem y.state.mem ∧ y.value.journal.length ≤ xs.length+(T+1) ∧
    y.state.time + logBits F y.value.journal ≤ s.time + allowance F base G.length T xs ∧
    y.state.peak ≤ s.peak + 2 * allowance F base G.length T xs

/-- Clock-independent observation of the same host run at any later fuel. -/
theorem invoke (one : One H G base F) (entry : Entry F base s x xs)
    (sol : Spec.Trial G x T total correct) :
    ∃ μ : PMF (Exit Mark), Contract H G F base s x xs T total μ ∧
      (2:ℝ≥0∞)/3 ≤ μ.toOuterMeasure {y | correct y.value.guest.mem} := by
  obtain ⟨μ, phys, law, support⟩ := one.run (entry.inv G) (T+1)
  change μ.map result = execute G x (T+1) at law
  refine ⟨μ, ⟨phys, law, ?_⟩, ?_⟩
  · intro y hy
    have member : result y ∈ (execute G x (T+1)).support := by
      rw [← law]
      exact (PMF.mem_support_map_iff ..).mpr ⟨y,hy,rfl⟩
    obtain ⟨halt,time,peak,ok⟩ := sol.1 _ member
    have h := support y hy
    have hpc := h.inv.pc
    change y.value.guest.halted = true at halt
    change y.value.guest.time ≤ T at time
    rw [Mark.pc, ite_eq_left halt] at hpc
    have cost : y.state.time + logBits F y.value.journal ≤ s.time + allowance F base G.length T xs := by
      have hc := h.cost
      simp only [potential,init,FasterSVP.RAM.init] at hc
      unfold allowance
      omega
    have space := peak_le_initial_plus_twice_elapsed H _ s y.state entry.well (phys.physical y hy)
    exact ⟨hpc,h.inv.live,halt,time,peak,ok,h.inv.regs,h.inv.image,h.frame,h.length,cost,by omega⟩
  · have h := sol.2
    rw [← law, PMF.toOuterMeasure_map_apply] at h
    exact h

theorem Contract.length {μ : PMF (Exit Mark)} (h : Contract H G F base s x xs T total μ)
    {y : Exit Mark} (hy : y ∈ μ.support) (wf : WellFormedBuffer y.value.guest.mem) :
    (readBits y.value.guest.mem).length ≤ y.value.journal.length ∧
    y.value.journal.length ≤ xs.length+(T+1) := by
  obtain ⟨_,_,_,_,_,_,_,im,_,len,_⟩ := h.returned y hy
  exact ⟨Heap.readBits_length_le im wf,len⟩

end CVPRelease.Invoke
