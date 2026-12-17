import ExactCVP.ReleaseLinkRateCosts

/-!
# Charging the physical return and cleanup

The return clock, journal and tick count can all depend on the random
path. A coupled exit retains the guest result for stating its law. The
host continuation receives the actual live state after erasure.
-/

namespace CVPRelease.LinkRate

open LinftySVP.Algorithm Guest Simulation CVPRelease.Flow
open LinftySVP.Algorithm.Structured (SameOutside)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open scoped ENNReal

variable {H G : Program} {B pc T : ℕ} {s t : State} {x : List Bool} {xs : List ℕ}
    {total correct : Memory → Prop} {μ : PMF (Exit Mark)}

theorem step_time_le (h : t ∈ (step H s).support) : s.time ≤ t.time := by
  unfold step FasterSVP.RAM.step at h
  split at h
  · obtain rfl := (PMF.mem_support_pure_iff ..).mp h
    exact le_rfl
  · split at h
    · obtain rfl := (PMF.mem_support_pure_iff ..).mp h
      exact le_rfl
    · obtain rfl := (PMF.mem_support_pure_iff ..).mp h
      exact Nat.le_add_right ..
    · obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp h
      exact Nat.le_add_right ..
    · obtain rfl := (PMF.mem_support_pure_iff ..).mp h
      exact Nat.le_add_right ..

theorem run_time_le {k : ℕ} (h : t ∈ (run H k s).support) : s.time ≤ t.time := by
  induction k generalizing s with
  | zero =>
    obtain rfl := (PMF.mem_support_pure_iff ..).mp h
    exact le_rfl
  | succ k ih =>
    obtain ⟨u, hu, ht⟩ := (PMF.mem_support_bind_iff ..).mp h
    exact (step_time_le hu).trans (ih ht)

/-- Recover a bound on the journal independently of any incoming clock. -/
theorem returned_costs (c : Invoke.Contract H G B pc s x xs T total μ)
    {y : Exit Mark} (hy : y ∈ μ.support) :
    let A := Invoke.allowance B pc G.length T xs
    y.state.time ≤ s.time + A ∧ logBits B y.value.journal ≤ A ∧
    Clear.budget B (boundary pc G.length) y.value.journal ≤
      eraseBound B (boundary pc G.length) (xs.length + (T+1)) A := by
  obtain ⟨_,_,_,_,_,_,_,_,_,len,cost,_⟩ := c.returned y hy
  have before := run_time_le (c.physical.physical y hy)
  have width : logBits B y.value.journal ≤ Invoke.allowance B pc G.length T xs := by omega
  exact ⟨by omega, width, budget_le _ _ len width⟩

/-- The deterministic tail and its footprint on one supported return.
The frame goes all the way back to the entry of the call. -/
structure Cleared (H : Program) (B ret : ℕ) (s : State) (y : Exit Mark) (t : State) : Prop where
  path : run H (Clear.steps y.value.journal.length) y.state = PMF.pure t
  live : t.halted = false
  pc : t.pc = ret + (Clear.code ret).length
  mem : t.mem = Clear.erase B y.value.journal.length y.state.mem
  frame : Frame B s.mem t.mem
  regs : Regs B 0 t.mem
  clean : Clean B t.mem
  writes : WritePrefix H y.state (Clear.steps y.value.journal.length)
    (Clear.writes B y.value.journal.length (Clear.dest B y.value.journal))
  outside : SameOutside (Clear.writes B y.value.journal.length (Clear.dest B y.value.journal))
    y.state.mem t.mem
  clock : t.time = y.state.time +
    Clear.bill B y.value.journal.length ret (Clear.dest B y.value.journal)

/-- No validity or success assumption on the guest output. The same
reserve bounds fuel and elapsed time, and twice it bounds peak growth. -/
theorem clear_return (c : Invoke.Contract H G B pc s x xs T total μ)
    (high : 257 ≤ B) (well : WellFormed s)
    (place : Placed H (boundary pc G.length) (Clear.code (boundary pc G.length)))
    {y : Exit Mark} (hy : y ∈ μ.support) :
    ∃ t : State, Cleared H B (boundary pc G.length) s y t ∧
      y.ticks + Clear.steps y.value.journal.length ≤ reserve B pc G.length T xs ∧
      t ∈ (run H (y.ticks + Clear.steps y.value.journal.length) s).support ∧
      t.time ≤ s.time + reserve B pc G.length T xs ∧
      t.peak ≤ s.peak + 2 * reserve B pc G.length T xs := by
  obtain ⟨start, live, _, _, _, _, regs, image, frame, _⟩ := c.returned y hy
  obtain ⟨t, path, running, stop, mem, fr, rt, clean, pre, same, clock, steps, elapsed⟩ :=
    Clear.run_clear high live start place regs image
  have full : t ∈ (run H (y.ticks + Clear.steps y.value.journal.length) s).support := by
    rw [run_add]
    exact (PMF.mem_support_bind_iff ..).mpr
      ⟨y.state, c.physical.physical y hy, by rw [path, PMF.mem_support_pure_iff]⟩
  obtain ⟨time, _, budget⟩ := returned_costs c hy
  have fuel := (c.physical.bounded y hy).trans (ticks_le_allowance B pc G.length T xs)
  have finish : t.time ≤ s.time + reserve B pc G.length T xs :=
    (elapsed.trans (Nat.add_le_add time budget)).trans_eq (Nat.add_assoc ..)
  have peak := peak_le_initial_plus_twice_elapsed _ _ _ _ well full
  exact ⟨t, ⟨path, running, stop, mem, frame.trans fr, rt, clean, pre, same, clock⟩,
    Nat.add_le_add fuel (steps.trans budget), full, finish, by omega⟩

/-- Attach a deterministic, path-dependent continuation to a coupled
segment. Observation resumes with exactly the remaining fuel. -/
theorem append_run {α : Type} {q : PMF (Exit α)} {a b : ℕ}
    (seg : Segment H s a q) (k : Exit α → ℕ) (out : Exit α → State)
    (tail : ∀ y ∈ q.support, y.ticks + k y ≤ b ∧ run H (k y) y.state = PMF.pure (out y))
    (le : a ≤ b) :
    Segment H s b (q.map fun y => (⟨y, out y, y.ticks + k y⟩ : Exit (Exit α))) := by
  constructor
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    exact (tail y hy).1
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    change out y ∈ (run H (y.ticks + k y) s).support
    rw [run_add]
    exact (PMF.mem_support_bind_iff ..).mpr
      ⟨y.state, seg.physical y hy, by rw [(tail y hy).2, PMF.mem_support_pure_iff]⟩
  · intro N hN
    rw [seg.resume N (le.trans hN), PMF.bind_map]
    apply Flow.bind_on
    intro y hy
    obtain ⟨bound, exec⟩ := tail y hy
    change run H (N - y.ticks) y.state = run H (N - (y.ticks + k y)) (out y)
    rw [show N - y.ticks = k y + (N - (y.ticks + k y)) by omega, run_add, exec, PMF.pure_bind]

/-- A joint distribution on supported returns and the subsequent live
host states. The value projection is for analysis only. -/
structure Finished (H : Program) (B ret : ℕ) (s : State) (fee : ℕ)
    (μ : PMF (Exit Mark)) (ν : PMF (Exit (Exit Mark))) : Prop where
  segment : Segment H s fee ν
  law : ν.map Exit.value = μ
  all : ∀ z ∈ ν.support, z.value ∈ μ.support ∧
    Cleared H B ret s z.value z.state ∧
    z.ticks = z.value.ticks + Clear.steps z.value.value.journal.length ∧
    z.state.time ≤ s.time + fee ∧ z.state.peak ≤ s.peak + 2 * fee

theorem finish_contract (c : Invoke.Contract H G B pc s x xs T total μ)
    (high : 257 ≤ B) (well : WellFormed s)
    (place : Placed H (boundary pc G.length) (Clear.code (boundary pc G.length))) :
    ∃ ν, Finished H B (boundary pc G.length) s (reserve B pc G.length T xs) μ ν := by
  classical
  let out (y : Exit Mark) : State :=
    if h : y ∈ μ.support then (clear_return c high well place h).choose else y.state
  have spec (y : Exit Mark) (hy : y ∈ μ.support) :
      Cleared H B (boundary pc G.length) s y (out y) ∧
      y.ticks + Clear.steps y.value.journal.length ≤ reserve B pc G.length T xs ∧
      (out y).time ≤ s.time + reserve B pc G.length T xs ∧
      (out y).peak ≤ s.peak + 2 * reserve B pc G.length T xs := by
    rw [show out y = _ from dite_eq_left hy]
    obtain ⟨ok, k, _, time, peak⟩ := (clear_return c high well place hy).choose_spec
    exact ⟨ok, k, time, peak⟩
  have seg := append_run (b := reserve B pc G.length T xs) c.physical
    (fun y => Clear.steps y.value.journal.length) out
    (fun y hy => ⟨(spec y hy).2.1, (spec y hy).1.path⟩)
    ((ticks_le_allowance B pc G.length T xs).trans (Nat.le_add_right ..))
  refine ⟨_, seg, ?_, ?_⟩
  · rw [PMF.map_comp]
    exact PMF.map_id _
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    obtain ⟨ok, _, time, peak⟩ := spec y hy
    exact ⟨hy,ok,rfl,time,peak⟩

end CVPRelease.LinkRate
