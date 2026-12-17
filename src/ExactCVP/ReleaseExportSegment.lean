import ExactCVP.ReleaseExportBounds
import ExactCVP.ReleaseExportObservation

/-!
# Composing the deterministic suffix with a random invocation

The guest cost is measured on the original program and its law is
preserved. The host steps, elapsed time, and peak below are physical.
-/

namespace CVPRelease.Export

open LinftySVP.Algorithm Guest Simulation CVPRelease.Flow

variable {P G : Program} {s t : State} {F out base pc cap j k n B T : ℕ}
  {g : Memory} {xs : List ℕ} {x : List Bool} {total : Memory → Prop}
  {μ : PMF (Exit Mark)} {y : Exit Mark}

/-- A single placed instruction list. The exit boundary of the compiler is
the entry of the copy, even when the supplied guest is empty. -/
def linkedCode (base : ℕ) (G : Program) : Program :=
  Compile.program base G ++ fullCode (boundary base G.length)

theorem linked_length (base : ℕ) (G : Program) :
    (linkedCode base G).length = 16 * G.length + 31 := by
  rw [linkedCode, List.length_append, Compile.program_size, fullCode_length]

theorem placed_linked (pre G post : Program) :
    Placed (pre ++ linkedCode pre.length G ++ post) pre.length (linkedCode pre.length G) := by
  intro j hj
  rw [List.getElem?_append_left (by rw [List.length_append]; omega),
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem linked_parts (pl : Placed P base (linkedCode base G)) :
    Placed P base (Compile.program base G) ∧
    Placed P (boundary base G.length) (fullCode (boundary base G.length)) := by
  unfold linkedCode at pl
  refine ⟨Address.placed_left pl, ?_⟩
  have tail := Address.placed_right pl
  rw [← Control.return_pc] at tail
  exact tail

/-- Fuel for the suffix is independent of all word widths. -/
def suffixFuel (cap n : ℕ) : ℕ := 12 + 8 * min cap n + Clear.steps n

theorem fullSteps_le (cap : ℕ) (le : j ≤ n) (z : ℤ) :
    fullSteps cap j z ≤ suffixFuel cap n := by
  unfold fullSteps suffixFuel steps guardSteps Valid loopSteps Clear.steps
  split_ifs <;> omega

theorem well_after (well : WellFormed s) (path : t ∈ (run P k s).support) : WellFormed t := by
  induction k generalizing s with
  | zero =>
    obtain rfl : t = s := (PMF.mem_support_pure_iff ..).mp path
    exact well
  | succ k ih =>
    obtain ⟨v, first, tail⟩ := (PMF.mem_support_bind_iff ..).mp path
    exact ih (step_wellFormed P s v well first) tail

theorem trial_space (h : Invoke.Contract P G F base s x xs T total μ) (hy : y ∈ μ.support) :
    space y.value.guest.mem ≤ T := by
  have mem : result y ∈ (execute G x (T+1)).support := by
    rw [← h.exactLaw]
    exact (PMF.mem_support_map_iff ..).mpr ⟨y, hy, rfl⟩
  have well : WellFormed y.value.guest :=
    well_after (P := G) (k := T+1) (init_wellFormed (loadBits x)) mem
  exact le_trans well (h.returned y hy).2.2.2.2.1

/-- Additional cost after reserving the journal potential. -/
def overhead (F pc cap n T : ℕ) : ℕ :=
  224 * ((1 + min cap n) * (1 + addressBits F + addressBits pc) + T + 1) +
  201 * ((n+1) * (1 + addressBits F + addressBits n + addressBits (pc+20)))

theorem fullBudget_uniform (hf : 257 ≤ F) (le : xs.length ≤ n) (spaceBound : space g ≤ T)
    (pc cap : ℕ) :
    fullBudget F pc cap g xs ≤ overhead F pc cap n T + 201 * logBits F xs := by
  have h₁ := Nat.mul_le_mul_right (1 + addressBits F + addressBits pc)
    (Nat.add_le_add_left (min_le_min_left cap le) 1)
  have w : addressBits xs.length ≤ addressBits n := Nat.size_le_size le
  have h₂ := Nat.mul_le_mul (Nat.add_le_add_right le 1)
    (show 1 + addressBits F + addressBits xs.length + addressBits (pc+20) ≤
      1 + addressBits F + addressBits n + addressBits (pc+20) by omega)
  have bound := fullBudget_le hf pc cap xs g
  unfold copyScale at bound
  unfold overhead
  omega

def linkedBudget (F base size cap T : ℕ) (xs : List ℕ) : ℕ :=
  201 * Invoke.allowance F base size T xs +
    overhead F (boundary base size) cap (xs.length+(T+1)) T

/-- The host's previous elapsed time is included only once. -/
theorem linked_time (h : Invoke.Contract P G F base s x xs T total μ) (hy : y ∈ μ.support)
    (hf : 257 ≤ F)
    (r : Released P F out (boundary base G.length) cap y.value.guest.mem y.value.journal
      y.state t) : t.time ≤ s.time + linkedBudget F base G.length cap T xs := by
  obtain ⟨_, _, _, _, _, _, _, _, _, le, credit, _⟩ := h.returned y hy
  have mono := time_mono (h.physical.physical y hy)
  have uniform := fullBudget_uniform hf le (trial_space h hy) (boundary base G.length) cap
  have final := r.time
  unfold linkedBudget
  omega

/-- A deterministic continuation can take different numbers of steps on
different outcomes. The pushforward retains the joint value and clock. -/
theorem continue_segment {α : Type} {law : PMF (Exit α)} (seg : Segment P s B law)
    (finish : Exit α → State) (ticks : Exit α → ℕ)
    (next : ∀ y ∈ law.support,
      run P (ticks y) y.state = PMF.pure (finish y) ∧ ticks y ≤ n) :
    Segment P s (B+n) (law.map fun y => Exit.mk y.value (finish y) (y.ticks + ticks y)) := by
  constructor
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    exact Nat.add_le_add (seg.bounded y hy) (next y hy).2
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    change finish y ∈ (run P (y.ticks + ticks y) s).support
    rw [run_add]
    exact (PMF.mem_support_bind_iff ..).mpr ⟨y.state, seg.physical y hy, by
      rw [(next y hy).1, PMF.mem_support_pure_iff]⟩
  · intro N hN
    rw [seg.resume N (by omega), PMF.bind_map]
    apply bind_on
    intro y hy
    have le : ticks y ≤ N-y.ticks := by
      have := seg.bounded y hy
      have := (next y hy).2
      omega
    change run P (N-y.ticks) y.state = run P (N-(y.ticks+ticks y)) (finish y)
    conv_lhs => rw [← Nat.add_sub_of_le le, run_add, (next y hy).1, PMF.pure_bind]
    rw [Nat.sub_sub]

end CVPRelease.Export
