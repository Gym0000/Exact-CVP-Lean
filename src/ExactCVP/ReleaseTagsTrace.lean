import ExactCVP.ReleaseTagsRaw

/-!
# Exact times of the indirect loads

In addition to the ordered footprint, the load schedule identifies the
actual instruction and its effective address at a unique supported step.
The header is loaded at step zero. Payload loads occur at multiples of ten.
-/

namespace CVPRelease.Tags

open Guest
open LinftySVP.Algorithm (Program Memory State Instr run run_add run_one step_deterministic
  deterministicState)
open LinftySVP.Algorithm.Structured (testState testState_pc)
open LinftySVP.Layered (memoryAddresses)

variable {P : Program} {s t : State} {F out pc n k l i a : ℕ} {g : Memory} {xs : List ℕ}

/-- A load of the indicated address, witnessed by a live pre-state
and the fetched machine opcode. -/
def LoadAt (P : Program) (s : State) (k a : ℕ) : Prop :=
  ∃ v ∈ (run P k s).support, v.halted = false ∧
    ∃ d p, P[v.pc]? = some (.load d p) ∧ (v.mem p).toNat = a

theorem load_shift (path : run P k s = PMF.pure t) : LoadAt P s (k+l) a ↔ LoadAt P t l a := by
  unfold LoadAt
  rw [run_add, path, PMF.pure_bind]

theorem LoadAt.mem (hit : LoadAt P s k a) (vis : Export.Visits out P s t n xs)
    (hk : k < n) (hi : out ≤ a) : a ∈ xs := by
  obtain ⟨v, hv, live, d, p, fetch, rfl⟩ := hit
  exact vis.atSteps k hk v hv live _ fetch _ (by simp [memoryAddresses]) hi

theorem LoadAt.first (hit : LoadAt P s 0 a) (hi : out ≤ a) {op : Instr}
    (fetch : P[s.pc]? = some op) : a ∈ Export.high out s.mem op := by
  obtain ⟨v, hv, _, d, p, found, eq⟩ := hit
  obtain rfl : v = s := (PMF.mem_support_pure_iff ..).mp hv
  obtain rfl := Option.some.inj (fetch.symm.trans found)
  exact List.mem_filter.mpr ⟨by simp [memoryAddresses, eq], decide_eq_true hi⟩

theorem unique_of_nodup (vis : Export.Visits out P s t n xs) (nd : xs.Nodup)
    (hi : out ≤ a) (hk : k < n) (hl : l < n) (x : LoadAt P s k a) (y : LoadAt P s l a) :
    k = l := by
  induction vis generalizing k l with
  | nil => omega
  | @cons s v t op n xs _ fetch step tail ih =>
    have disj := nd.disjoint
    have rest := (List.nodup_append'.mp nd).2.1
    cases k with
    | zero =>
      cases l with
      | zero => rfl
      | succ l =>
        rw [Nat.add_comm l 1, load_shift step] at y
        exact (disj (x.first hi fetch) (y.mem tail (by omega) hi)).elim
    | succ k =>
      rw [Nat.add_comm k 1, load_shift step] at x
      cases l with
      | zero => exact (disj (y.first hi fetch) (x.mem tail (by omega) hi)).elim
      | succ l =>
        rw [Nat.add_comm l 1, load_shift step] at y
        exact congrArg Nat.succ (ih rest (by omega) (by omega) x y)

theorem round_load (pl : Layout P pc) (live : s.halted = false) (start : s.pc = pc+8)
    (dst : s.mem 216 = (out : ℤ)) (len : s.mem 228 = ↑(n+1 : ℕ)) :
    LoadAt P s 2 (out+(n+1)) := by
  let u := testState 228 (pc+10) s
  have first : run P 1 s = PMF.pure u :=
    LinftySVP.Layered.test_run live (by rw [start]; exact pl.test)
  have up : u.pc = pc+10 := by
    rw [show u = testState 228 (pc+10) s from rfl, testState_pc, len, ite_eq_left (by omega)]
  let v := deterministicState u (.add 233 216 228)
  have op : P[u.pc]? = some (.add 233 216 228) := by
    rw [up]
    exact pl.fetch 0 (by decide)
  have path : run P 2 s = PMF.pure v := by
    rw [show 2 = 1+1 from rfl, run_add, first, PMF.pure_bind, run_one]
    exact step_deterministic P u _ rfl op (by simp) (by simp)
  have fetch : P[v.pc]? = some (.load 234 233) := by
    change P[u.pc+1]? = _
    rw [up]
    exact pl.fetch 1 (by decide)
  refine ⟨v, by rw [path, PMF.mem_support_pure_iff], rfl, 234, 233, fetch, ?_⟩
  change ((s.mem.update 233 (s.mem 216 + s.mem 228)) 233).toNat = _
  rw [Finsupp.update_apply, ite_eq_left rfl, dst, len]
  omega

theorem loop_load (pl : Layout P pc) (live : s.halted = false) (start : s.pc = pc+8)
    (buf : Buffer out n g s.mem) (c : Constants s.mem) (len : s.mem 228 = ↑n)
    (hi : i < n) : LoadAt P s (10*(n-1-i)+2) (out+(i+1)) := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
    · obtain ⟨v, head, back, left, _⟩ := run_round pl live start buf c len rfl
      have next := buf.preserve (Nat.le_succ n) (head.enlarge work_sub).frame
      rw [show 10*(n+1-1-i)+2 = 10 + (10*(n-1-i)+2) by omega, load_shift head.run_eq]
      exact ih head.live back next (c.preserve head.frame) left lt
    · rw [show 10*(i+1-1-i)+2 = 2 by omega]
      exact round_load pl live start buf.dst len

/-- Absolute step within the fragment for physical address out+i. -/
def loadStep (n i : ℕ) := if i = 0 then 0 else 10*(n+1-i)

theorem Raw.load_step (r : Raw P F out pc n g s t) (hi : i ≤ n) :
    LoadAt P s (loadStep n i) (out+i) := by
  cases i with
  | zero =>
    have found : P[s.pc]? = some (.load 228 216) := by
      rw [r.entry]
      exact r.placement 0 (by rw [code_length]; decide)
    exact ⟨s, (PMF.mem_support_pure_iff ..).mpr rfl, r.entryLive, 228, 216, found,
      by rw [r.buffer.dst, Int.toNat_natCast, Nat.add_zero]⟩
  | succ i =>
    have pl := layout r.placement
    obtain ⟨v, head, vp, c, len, _⟩ := run_setup pl r.entryLive r.entry r.buffer r.header
    rw [show loadStep n (i+1) = 8 + (10*(n-1-i)+2) by unfold loadStep; split <;> omega,
      load_shift head.run_eq]
    exact loop_load pl head.live vp (r.buffer.preserve le_rfl head.frame) c len hi

/-- Complete schedule at all addresses at or beyond the output, including
a possibly invalid stream and all unused capacity. -/
theorem Raw.load_iff (r : Raw P F out pc n g s t) (hk : k < steps n) :
    LoadAt P s k (out+i) ↔ i ≤ n ∧ k = loadStep n i := by
  constructor
  · intro hit
    have high := Nat.le_add_right out i
    have mem := hit.mem r.path.visits hk high
    rw [List.mem_cons, mem_cells] at mem
    have hi : i ≤ n := by omega
    have bound : loadStep n i < steps n := by rw [steps_eq, loadStep]; split <;> omega
    exact ⟨hi, unique_of_nodup r.path.visits (cells_nodup ..) high hk bound hit (r.load_step hi)⟩
  · rintro ⟨hi, rfl⟩
    exact r.load_step hi

theorem Raw.unique_load (r : Raw P F out pc n g s t) (hi : i ≤ n) :
    ∃! k, k < steps n ∧ LoadAt P s k (out+i) := by
  refine ⟨loadStep n i, ⟨?_, r.load_step hi⟩, fun k h => ((r.load_iff h.1).mp h.2).2⟩
  rw [steps_eq, loadStep]
  split <;> omega

#print axioms Raw.load_iff
#print axioms Raw.unique_load

end CVPRelease.Tags
