import ExactCVP.ReleasePublicCopyLow

/-!
# Explicit halt inside a live caller

A halt certificate retains the last live breakpoint and the instruction
fetched there. All counters in the result are the actual machine counters.
-/

namespace CVPRelease.PublicCopy

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.RAM.Lib.Build (Trace)
open RSA.Machine.Primitives

variable {H : Program} {s t z : State} {w : Window} {p L i k j pc C : ℕ}
  {bs : List Bool} {E : Finset ℕ}

/-- Exactly k live instructions followed by the explicit halt at pc. -/
structure Halted (H : Program) (s t : State) (k pc C : ℕ) (E : Finset ℕ) (bs : List Bool) : Prop where
  before : ∃ u : State, run H k s = PMF.pure u ∧ u.halted = false ∧ u.pc = pc ∧
    t = u.advance 1 u.pc u.mem true
  fetch : H[pc]? = some .halt
  targets : WritePrefix H s (k+1) E
  stores : Spec.Stores t.mem bs
  time : t.time ≤ s.time + C

namespace Halted

theorem run_eq (h : Halted H s t k pc C E bs) : run H (k+1) s = PMF.pure t := by
  obtain ⟨u, path, live, pos, rfl⟩ := h.before
  rw [run_add, path, PMF.pure_bind, run_one, step_halt H u live (by rw [pos]; exact h.fetch)]

theorem stopped (h : Halted H s t k pc C E bs) : t.halted = true := by
  obtain ⟨_, _, _, _, rfl⟩ := h.before
  rfl

theorem final_pc (h : Halted H s t k pc C E bs) : t.pc = pc := by
  obtain ⟨_, _, _, pos, rfl⟩ := h.before
  exact pos

theorem later (h : Halted H s t k pc C E bs) (enough : k+1 ≤ j) :
    run H j s = PMF.pure t := by
  conv_lhs => rw [← Nat.add_sub_of_le enough, run_add, h.run_eq, PMF.pure_bind]
  exact run_halted H _ t h.stopped

theorem member (h : Halted H s t k pc C E bs) : t ∈ (run H (k+1) s).support := by
  rw [h.run_eq, PMF.mem_support_pure_iff]

theorem live_at (h : Halted H s t k pc C E bs) (hi : i ≤ k)
    (hz : z ∈ (run H i s).support) : z.halted = false := by
  obtain ⟨u, path, live, _⟩ := h.before
  obtain ⟨v, hv, tail⟩ := run_support_extend H s z hi hz
  rw [path, PMF.mem_support_pure_iff] at hv
  subst v
  by_contra bad
  rw [run_halted _ _ _ (Bool.eq_true_of_not_eq_false bad), PMF.mem_support_pure_iff] at tail
  exact bad (tail ▸ live)

theorem frame_at (h : Halted H s t k pc C E bs) (hz : z ∈ (run H i s).support) :
    SameOutside E s.mem z.mem := by
  by_cases early : i ≤ k+1
  · exact h.targets.frame i early z hz
  · rw [h.later (by omega), PMF.mem_support_pure_iff] at hz
    subst z
    exact h.targets.frame _ le_rfl t h.member

theorem frame (h : Halted H s t k pc C E bs) : SameOutside E s.mem t.mem :=
  h.frame_at h.member

/-- No reset at entry, exit or any shorter observation. -/
theorem counters (h : Halted H s t k pc C E bs) (hz : z ∈ (run H i s).support) :
    s.time ≤ z.time ∧ z.time ≤ t.time ∧ s.peak ≤ z.peak ∧ z.peak ≤ t.peak := by
  obtain ⟨a, b⟩ := FasterSVP.RAM.run_mono H i s z hz
  by_cases early : i ≤ k+1
  · obtain ⟨v, hv, tail⟩ := run_support_extend H s z early hz
    rw [h.run_eq, PMF.mem_support_pure_iff] at hv
    subst v
    obtain ⟨c, d⟩ := FasterSVP.RAM.run_mono H _ z t tail
    exact ⟨a, c, b, d⟩
  · rw [h.later (by omega), PMF.mem_support_pure_iff] at hz
    subst z
    exact ⟨a, le_rfl, b, le_rfl⟩

theorem peak (h : Halted H s t k pc C E bs) (wf : WellFormed s) :
    t.peak ≤ s.peak + 2*C := by
  have := peak_le_initial_plus_twice_elapsed H _ s t wf h.member
  have := h.time
  omega

theorem well_at (h : Halted H s t k pc C E bs) (wf : WellFormed s)
    (hz : z ∈ (run H i s).support) : WellFormed z ∧ z.time ≤ s.time+C ∧ z.peak ≤ s.peak+2*C :=
  ⟨Verdict.run_wellFormed H i wf hz, (h.counters hz).2.1.trans h.time,
    (h.counters hz).2.2.2.trans (h.peak wf)⟩

/-- Prepend a real returning computation with its own time and write set. -/
theorem prepend {u : State} {D : ℕ} {F : Finset ℕ} (h : Halted H u t k pc C E bs)
    (path : run H j s = PMF.pure u) (time : u.time ≤ s.time + D) (wr : WritePrefix H s j F) :
    Halted H s t (j+k) pc (D+C) (F ∪ E) bs := by
  obtain ⟨v, endRun, live, pos, eq⟩ := h.before
  refine ⟨⟨v, ?_, live, pos, eq⟩, h.fetch, ?_, h.stores, ?_⟩
  · rw [run_add, path, PMF.pure_bind, endRun]
  · rw [Nat.add_assoc]
    exact writePrefix_append path (writePrefix_mono wr Finset.subset_union_left)
      (writePrefix_mono h.targets Finset.subset_union_right)
  · have := h.time
    omega

end Halted

theorem halt_span (live : s.halted = false) (fetch : H[s.pc]? = some .halt) :
    Span w pc H s (s.advance 1 s.pc s.mem true) 1 := by
  refine ⟨(run_one ..).trans (step_halt H s live fetch),
    Constructors.ResourceRulesReturning.one _ _ _ _ _ fetch trivial, ?_⟩
  change s.time + 1 ≤ _
  rw [Nat.mul_one]
  unfold Window.unit price
  omega

/-- Time allowance including the final opcode. -/
def budget (p pc L : ℕ) : ℕ := (window p L).unit (pc+57) * ticks L + 1

theorem fuel_le_budget (p pc L : ℕ) : ticks L + 1 ≤ budget p pc L := by
  have h : 1 ≤ (window p L).unit (pc+57) := by unfold Window.unit price; omega
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ h) _

/-- A uniform linear factor in L and a quadratic polynomial in the bit
length of p + pc + 2. The caller may have an arbitrarily long suffix. -/
def timeBound (p pc L : ℕ) : ℕ :=
  let d := addressBits (p+pc+2)
  (1 + 3*(d+1) + (d+4)^2) * (9*L + 40)

theorem budget_poly (above : 257 < p) (sep : L+1 ≤ p) (pc : ℕ) :
    budget p pc L ≤ timeBound p pc L := by
  let d := addressBits (p+pc+2)
  have bits_le : addressBits (max (p+L+1) (pc+57)) ≤ d+1 := by
    apply Nat.size_le.mpr
    have lt : p+pc+2 < 2^d := Nat.lt_size_self _
    rw [pow_succ]
    omega
  have unit : (window p L).unit (pc+57) ≤ 1 + 3*(d+1) + (d+4)^2 := by
    simp only [Window.unit, Window.env, window, price, Nat.zero_add]
    exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 3 bits_le) 1)
      (Nat.pow_le_pow_left (by omega) 2)
  have pos : 1 ≤ (window p L).unit (pc+57) := by unfold Window.unit price; omega
  calc
    budget p pc L ≤ (window p L).unit (pc+57) * (ticks L + 1) := by
      rw [budget, Nat.mul_add, Nat.mul_one]
      omega
    _ ≤ _ := Nat.mul_le_mul unit (ticks_linear _)

end CVPRelease.PublicCopy

#print axioms CVPRelease.PublicCopy.Halted.run_eq
#print axioms CVPRelease.PublicCopy.Halted.well_at
#print axioms CVPRelease.PublicCopy.budget_poly
