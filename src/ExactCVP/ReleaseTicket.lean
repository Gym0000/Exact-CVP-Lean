import ExactCVP.Base
import ExactCVP.ReleaseTicketPhysical

/-!
# Resident cumulative-weight lookup

`search` is one fixed returning RAM fragment. Its inputs are the base, record
count and ticket in 200, 201 and 202. Register 20 returns the first index with
a strictly greater cumulative weight, or the record count on a miss.

Use `sample_runs` to compose the fragment with other library code, or
`search_placed` for the exact ordered load trace and the elapsed time in an
arbitrary caller program. Only registers 20 through 27 and cell 256 are clobbered.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Ticket

variable {N base t : ℕ} {p : Fin N → ℕ} {w : Window} {m u : Memory}
    {P : Program} {s z : State} {hne : 0 < N}

theorem search_size : (lowered search).size = 21 := rfl

/-- The two address-sized inputs and the data-sized inputs are charged separately.
The address of each cumulative word is strictly below the memory limit. -/
theorem Entry.input_bounds (e : Entry m base p t) (b : Bounds w base p t) :
    bits (m 200) ≤ addressBits w.hi ∧ bits (m 201) ≤ addressBits w.hi ∧
      bits (m 202) ≤ w.width ∧
      ∀ i : Fin N, base+i.val < w.hi ∧ bits (m (base+i.val)) ≤ w.width := by
  rw [e.ptr, e.len, e.ticket]
  have fit := b.fits
  refine ⟨address_bits_le (by omega), address_bits_le (by omega), b.ticket, fun i => ?_⟩
  rw [e.cells i]
  exact ⟨by omega, b.cells i⟩

theorem index_isLeast (p : Fin N → ℕ) (t : ℕ) :
    IsLeast {k | k ≤ N ∧ exceeds p t k} (index p t) :=
  ⟨⟨index_le p t, index_spec p t⟩, fun _ h => index_min h.2⟩

/-- A uniform bound in terms of the number of records, regardless of ticket width. -/
theorem budget_le_log (hne : 0 < N) : budget N ≤ 34 * Nat.log 2 (N+1) := by
  have pos : 0 < Nat.log 2 (N+1) := Nat.log_pos (by decide) (by omega)
  have mono : Nat.log 2 N ≤ Nat.log 2 (N+1) := Nat.log_mono_right (Nat.le_succ N)
  unfold budget fuel
  omega

/-- The descriptor and all cumulative words survive the call. The answer is a
natural number in a signed RAM cell, with an exact criterion for each possible return. -/
structure Result (u : Memory) (base : ℕ) (p : Fin N → ℕ) (t : ℕ) (hne : 0 < N) : Prop
    extends Entry u base p t where
  answer : u 20 = (index p t : ℤ)
  cut : ∀ i : Fin N, u 20 ≤ (i.val : ℤ) ↔ t < p i
  occurs : ∀ i : Fin N, u 20 = (i.val : ℤ) ↔ before p i ≤ t ∧ t < p i
  miss : u 20 = (N : ℤ) ↔ total p hne ≤ t

theorem result_of_answer (hne : 0 < N) (sorted : Monotone p) (e : Entry u base p t)
    (answer : u 20 = (index p t : ℤ)) : Result u base p t hne where
  toEntry := e
  answer := answer
  cut i := by rw [answer, Int.ofNat_le, index_le_iff sorted]
  occurs i := by rw [answer, Int.ofNat_inj, occurrence sorted]
  miss := by rw [answer, Int.ofNat_inj, sentinel sorted hne]

theorem Result.skip_zero (r : Result u base p t hne) (i : Fin N) (zero : mass p i = 0) :
    u 20 ≠ (i.val : ℤ) := by
  rw [Ne, r.occurs]
  unfold mass at zero
  omega

/-- Minimal register interface for sequential composition. -/
theorem search_runs (b : Bounds w base p t) (sorted : Monotone p) (e : Entry m base p t) :
    Runs w search m (budget N) writes (fun u => u 20 = (index p t : ℤ)) := by
  obtain ⟨_, path, done⟩ := search_path b sorted e
  exact path.runs (ticks_le p t) done.lower

/-- Composable nonempty sampler, including the exact interval and sentinel laws. -/
theorem sample_runs (hne : 0 < N) (sorted : Monotone p) (b : Bounds w base p t)
    (e : Entry m base p t) :
    Runs w search m (budget N) writes (fun u => Result u base p t hne) :=
  (search_runs b sorted e).result fun _ fr ans =>
    result_of_answer hne sorted (e.frame b fr) ans

/-- A direct certificate of the actual return count and the write prefix at
every placement, independent of any larger time allowance in a caller. -/
theorem search_prefix (b : Bounds w base p t) (sorted : Monotone p) (e : Entry m base p t) :
    PrefixIn search m (ticks p t) writes := by
  obtain ⟨_, path, _⟩ := search_path b sorted e
  exact path.prefixIn

/-- A single physical execution. Its final state and exact instruction count
are shared by all valid price limits. -/
structure Execution (w : Window) (P : Program) (s z : State) (base : ℕ) (p : Fin N → ℕ)
    (t : ℕ) (hne : 0 < N) : Prop where
  bounds : Bounds w base p t
  pc : z.pc = s.pc + (lowered search).size
  live : z.halted = false
  result : Result z.mem base p t hne
  frame : SameOutside writes s.mem z.mem
  span : ∀ L, s.pc + (lowered search).size ≤ L → Span w L P s z (ticks p t)
  trace : Executed P writes s (ticks p t) (loadLog base p (visits p t))

/-- A caller may put the fixed fragment at any program counter. The initial
clock, peak, scratch cells and all unrelated memory are unrestricted. -/
theorem search_placed (hne : 0 < N) (sorted : Monotone p) (b : Bounds w base p t)
    (e : Entry s.mem base p t) (live : s.halted = false)
    (placed : At P s.pc (fragment ctl (lowered search) s.pc)) :
    ∃ z, Execution w P s z base p t hne := by
  obtain ⟨u, path, done⟩ := search_path b sorted e
  obtain ⟨z, mem, pc, ok, span⟩ := path.steps s rfl
  refine ⟨z, b, pc, ok live, ?_, ?_, span P live placed, path.trace P s rfl live placed⟩
  · rw [mem]
    exact result_of_answer hne sorted (e.frame b path.frame) done.lower
  · rw [mem]
    exact path.frame

namespace Execution

variable (x : Execution w P s z base p t hne)

include x

theorem returned : run P (ticks p t) s = PMF.pure z :=
  (x.span _ le_rfl).run

/-- Source address and operand bounds plus a bound on the actual RAM clock.
The placement limit is used to price jump destinations. -/
theorem charged {L : ℕ} (limit : s.pc + (lowered search).size ≤ L) :
    LinkedBounds.PrefixBounds P s (ticks p t) w.hi
        (w.width + addressBits (max w.hi L) + 2) ∧
      z.time ≤ s.time + w.unit L * budget N := by
  have f := x.span L limit
  exact ⟨f.prefix, f.time.trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (ticks_le p t)) _)⟩

/-- Every supported prefix preserves all caller cells outside the scratch set. -/
theorem preserved {j : ℕ} (hj : j ≤ ticks p t) {v : State}
    (hv : v ∈ (run P j s).support) : SameOutside writes s.mem v.mem :=
  x.trace.writes.frame j hj v hv

theorem read_only {j : ℕ} (hj : j < ticks p t) {v : State}
    (hv : v ∈ (run P j s).support) (live : v.halted = false)
    {op : Instr} (fetch : P[v.pc]? = some op) (i : Fin N) :
    writeTarget v.mem op ≠ some (base+i.val) :=
  no_array_write x.bounds x.trace.writes hj hv live fetch i

/-- All cumulative words have their original values throughout the execution. -/
theorem resident {j : ℕ} (hj : j ≤ ticks p t) {v : State}
    (hv : v ∈ (run P j s).support) (i : Fin N) :
    v.mem (base+i.val) = (p i : ℤ) := by
  have out := x.bounds.cell_out i
  exact ((x.preserved hj hv) _ out).trans ((x.frame _ out).symm.trans (x.result.cells i))

/-- Every listed midpoint is physically loaded, and there are no other indirect reads.
The stronger ordered statement, including multiplicity, is `x.trace`. -/
theorem loads (a : ℕ) (v : ℤ) :
    Loaded P s (ticks p t) a v ↔ ∃ i ∈ visits p t, base+i.val = a ∧ (p i : ℤ) = v := by
  rw [x.trace.loaded_iff, loadLog_mem]

theorem midpoint_read (i : Fin N) (hi : i ∈ visits p t) :
    Loaded P s (ticks p t) (base+i.val) (p i : ℤ) :=
  (x.loads _ _).mpr ⟨i, hi, rfl, rfl⟩

end Execution
end CVPRelease.Ticket
