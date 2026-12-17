import ExactCVP.ReleaseParseDynamicRun
import ExactCVP.ReleaseParsePlaced

/-!
# Placing the structured text in a live host

The duration, entire exit state and physical write restriction can be
chosen before the caller program is known. All jumps are compiled at
the actual incoming PC. No counter is reset.
-/

namespace CVPRelease.Parse.Dynamic

open LinftySVP.Algorithm (Program State Memory WellFormed run space bits)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Layered.Main.Impl.Kit (Steps Span)
open RSA.RAM.Lib (PrefixIn WordsAt)
open RSA.RAM.Lib.Compose (Runs)
open CVPBase.Encoding
open CVPBase.IntegerStream (Slice)

/-- Exact expansion of the structured pricing window times the step bound. -/
def budget (e F L : ℕ) :=
  let A := (max F (e + 36)).size
  (1 + 3 * A + (L + A + 2 + 1)^2) * (22 * L + 9)

/-- The structured entry uses three actual input registers. -/
structure Source (m : Memory) (d a L F : ℕ) : Prop extends Layout d a L F where
  ptr : m 1 = ↑a
  len : m 0 = ↑L
  destination : m 7 = ↑d
  tags : Tagged m a L

/-- A whole-text certificate and the actual charged run it induces at this placement. -/
structure Returned (P : Program) (s : State) (d a F : ℕ) (xs : List Bool)
    (fs : List Signed) (tail : List Bool) (j : ℕ) (t : State) : Prop where
  steps : Steps (window F xs.length) text s.mem t.mem j
  pre : PrefixIn text s.mem j (domain d fs.length)
  frame : SameOutside (domain d fs.length) s.mem t.mem
  span : Span (window F xs.length) (s.pc + 36) P s t j
  writes : WritePrefix P s j (domain d fs.length)
  pc : t.pc = s.pc + 36
  live : t.halted = false
  result : Result d a xs fs tail t.mem
  duration : j ≤ 22 * xs.length + 9
  time : t.time ≤ s.time + budget s.pc F xs.length
  well : WellFormed t
  peak : t.peak ≤ max s.peak (space s.mem) + 2 * (t.time - s.time)

variable {P : Program} {s t v : State} {d a L F j k n : ℕ}
  {xs tail : List Bool} {fs : List Signed} {z : Spec.Coeff n}

theorem Returned.runs (h : Returned P s d a F xs fs tail j t) :
    Runs (window F xs.length) text s.mem (22 * xs.length + 9) (domain d fs.length)
      (Result d a xs fs tail) :=
  ⟨t.mem, j, h.steps, h.duration, h.result, h.frame, h.pre⟩

theorem Returned.law (h : Returned P s d a F xs fs tail j t) :
    run P j s = PMF.pure t := h.span.run

theorem Returned.resume (h : Returned P s d a F xs fs tail j t) (fuel : ℕ) :
    run P (j + fuel) s = run P fuel t := Input.continue_run h.law fuel

theorem Returned.prefix_bounds (h : Returned P s d a F xs fs tail j t)
    (le : k ≤ j) (hv : v ∈ (run P k s).support) :
    v.halted = false ∧ v.time ≤ s.time + budget s.pc F xs.length ∧
    v.peak ≤ max s.peak (space s.mem) + 2 * budget s.pc F xs.length ∧
    SameOutside (domain d fs.length) s.mem v.mem := by
  obtain ⟨u, hu, rest⟩ := LinftySVP.Algorithm.run_support_extend P s v le hv
  rw [h.law, PMF.mem_support_pure_iff] at hu
  subst u
  obtain ⟨time, peak⟩ := FasterSVP.RAM.run_mono P _ v t rest
  refine ⟨?_, time.trans h.time, ?_, h.writes.frame k le v hv⟩
  · cases halt : v.halted with
    | false => rfl
    | true =>
      rw [LinftySVP.Algorithm.run_halted _ _ _ halt, PMF.mem_support_pure_iff] at rest
      have := h.live
      rw [rest, halt] at this
      contradiction
  · have := h.time
    have := h.peak
    omega

/-- High bank preservation and no change to the dirty unused capacity,
even when the output array follows the input. -/
theorem Returned.protected (h : Returned P s d a F xs fs tail j t)
    (layout : Layout d a xs.length F) (i : ℕ) (hi : d + fs.length ≤ i ∨ F ≤ i) :
    t.mem i = s.mem i := by
  have := h.result.split.count
  have := layout.dst
  have := layout.output
  exact h.frame i (by rw [mem_domain]; omega)

/-- From any given framing the run is uniform in the containing program. -/
theorem uniform (live : s.halted = false) (layout : Layout d a xs.length F)
    (ptr : s.mem 1 = ↑a) (len : s.mem 0 = ↑xs.length) (dst : s.mem 7 = ↑d)
    (raw : Slice s.mem a xs) (fr : Framing xs fs tail) :
    ∃ j t, ∀ P, At P s.pc (image s.pc) → Returned P s d a F xs fs tail j t := by
  obtain ⟨m, j, path, duration, result, frame, pre⟩ := runs layout ptr len dst raw fr
  obtain ⟨t, mem, pc, halt, span⟩ := path s rfl
  rw [text_size] at pc
  rw [← mem] at result path frame
  refine ⟨j, t, ?_⟩
  intro P place
  have exec := span P live place (s.pc + 36) (by rw [text_size])
  have fetch : P[s.pc]? = some (.const 3 1) := place 0 (by rw [image_length]; decide)
  obtain ⟨well, peak⟩ := peak_after_first fetch (by simp) (by simp) live exec.run (by omega)
  exact ⟨path, pre, frame, exec, pre P s rfl live place, pc, halt live, result, duration,
    exec.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ duration) _), well, peak⟩

/-- A placement-independent run for arbitrary tags. No framing or rank premise. -/
theorem all_inputs (live : s.halted = false) (src : Source s.mem d a L F) :
    let xs := read s.mem a L
    ∃ fs tail j t, Framing xs fs tail ∧
      ∀ P, At P s.pc (image s.pc) → Returned P s d a F xs fs tail j t := by
  intro xs
  obtain ⟨fs, tail, fr⟩ := split_exists xs
  have length : xs.length = L := read_length ..
  obtain ⟨j, t, host⟩ := uniform live (show Layout d a xs.length F by rw [length]; exact src.toLayout)
    src.ptr (by rw [length]; exact src.len) src.destination src.tags.slice fr
  exact ⟨fs, tail, j, t, fr, host⟩

/-- Real flags, count, contiguous values and charges for a particular host. -/
theorem placed_run (place : At P s.pc (image s.pc)) (live : s.halted = false)
    (src : Source s.mem d a L F) :
    let xs := read s.mem a L
    ∃ fs tail j t, Returned P s d a F xs fs tail j t ∧
      (t.mem 9 = 1 ↔ ∃ gs, xs = pack gs) ∧
      (t.mem 9 = 0 ↔ ∃ gs rest, xs = pack gs ++ rest ∧ Truncated rest) ∧
      t.mem 11 = ↑fs.length ∧ WordsAt t.mem d (fs.map Signed.integer) ∧
      j ≤ 22 * L + 9 ∧ t.time ≤ s.time + budget s.pc F L ∧
      (∀ i, F ≤ i → t.mem i = s.mem i) ∧
      ∀ fuel, run P (j + fuel) s = run P fuel t := by
  intro xs
  obtain ⟨fs, tail, j, t, _, hosts⟩ := all_inputs live src
  have h := hosts P place
  have len : (read s.mem a L).length = L := read_length ..
  have layout : Layout d a (read s.mem a L).length F := by rw [len]; exact src.toLayout
  exact ⟨fs, tail, j, t, h, h.result.status.1, h.result.status.2, h.result.count,
    h.result.table, by simpa using h.duration, by simpa using h.time,
    fun i hi => h.protected layout i (Or.inr hi), h.resume⟩

/-- Canonical payload with arbitrary read-only placement of its source. -/
theorem answer_placed (place : At P s.pc (image s.pc)) (live : s.halted = false)
    (layout : Layout d a (payload z).length F)
    (ptr : s.mem 1 = ↑a) (len : s.mem 0 = ↑(payload z).length) (dst : s.mem 7 = ↑d)
    (raw : Slice s.mem a (payload z)) :
    ∃ j t, Returned P s d a F (payload z) (fields z) [] j t ∧
      t.mem 9 = 1 ∧ t.mem 11 = ↑n ∧ WordsAt t.mem d (List.ofFn z) ∧
      (∀ i : Fin n, t.mem (d + i.val) = z i ∧
        bits (t.mem (d + i.val)) = (Signed.ofInt (z i)).digits.length) ∧
      SameOutside (domain d n) s.mem t.mem := by
  have fr : Framing (payload z) (fields z) [] :=
    ⟨by rw [payload_eq, List.append_nil], Or.inl rfl⟩
  obtain ⟨j, t, hosts⟩ := uniform live layout ptr len dst raw fr
  have h := hosts P place
  have table := h.result.table
  rw [fields, integers_ofInt] at table
  refine ⟨j, t, h, h.result.flag, by simpa using h.result.count, table, ?_, by simpa using h.frame⟩
  intro i
  have val : t.mem (d + i.val) = z i := by
    simpa using RSA.RAM.Lib.Compose.wordsAt_get table i.val (by simp)
  exact ⟨val, by rw [val, Signed.digits_length]; rfl⟩

end CVPRelease.Parse.Dynamic

#print axioms CVPRelease.Parse.Dynamic.uniform
#print axioms CVPRelease.Parse.Dynamic.placed_run
#print axioms CVPRelease.Parse.Dynamic.Returned.prefix_bounds
#print axioms CVPRelease.Parse.Dynamic.answer_placed
