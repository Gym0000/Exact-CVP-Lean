import ExactCVP.ReleaseTransportRuns

/-!
# A live return at an arbitrary absolute address

All prefix observations and the charged clock refer to the same physical
execution. The endpoint is independent of the caller's choice of price limit.
-/

namespace CVPRelease.Transport

open LinftySVP.Algorithm (Program State run run_add run_one run_halted run_support_extend
  addressBits bits step_const constState space WellFormed advance_wellFormed exec_space_growth
  run_peak_time_invariant)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib
open Spec (Coeff)

variable {n L w base src dst j : ℕ} {U : Tiny.Change n} {z : Coeff n}
  {H : Program} {s t v : State}

/-- An exact, deterministic breakpoint with its placement and local proof. -/
structure Return (H : Program) (s t : State) (L w base src dst : ℕ)
    (U : Tiny.Change n) (z : Coeff n) : Prop where
  entry : Entry L w base src dst U z s.mem
  running : s.halted = false
  here : At H s.pc (program s.pc)
  pc : t.pc = s.pc + 54
  live : t.halted = false
  out : Output L dst (Tiny.push U z) t.mem
  frame : SameOutside (writes dst n) s.mem t.mem
  localWrites : PrefixIn text s.mem (ticks n) (writes dst n)
  targets : WritePrefix H s (ticks n) (writes dst n)
  span : ∀ lim, s.pc+54 ≤ lim → Span (window L w dst n) lim H s t (ticks n)

theorem placed (h : Entry L w base src dst U z s.mem)
    (live : s.halted = false) (here : At H s.pc (program s.pc)) :
    ∃ t, Return H s t L w base src dst U z := by
  obtain ⟨u, path, out⟩ := exact_run h
  obtain ⟨t, mem, pc, running, spans⟩ := path.steps s rfl
  subst u
  exact ⟨t, h, live, here, pc, running live, out, path.frame, path.writes,
    path.writes H s rfl live here, spans H live here⟩

namespace Return

variable (r : Return H s t L w base src dst U z)
include r

theorem run_eq : run H (ticks n) s = PMF.pure t := (r.span _ le_rfl).run

theorem member : t ∈ (run H (ticks n) s).support := by
  rw [r.run_eq, PMF.mem_support_pure_iff]

theorem resume (enough : ticks n ≤ j) : run H j s = run H (j - ticks n) t := by
  conv_lhs => rw [← Nat.add_sub_of_le enough, run_add, r.run_eq, PMF.pure_bind]

theorem row : ExitFields.Row L (fieldBound L dst.size) ⟨Tiny.push U z, t, ticks n⟩ :=
  r.out.row r.entry.high r.entry.rank_le r.live _

/-- Exact deterministic segment, ready to compose after either selection law. -/
theorem segment : Flow.Segment H s (ticks n)
    (PMF.pure (Flow.Exit.mk (Tiny.push U z) t (ticks n))) := by
  constructor
  · intro x hx
    obtain rfl := (PMF.mem_support_pure_iff ..).mp hx
    exact le_rfl
  · intro x hx
    obtain rfl := (PMF.mem_support_pure_iff ..).mp hx
    exact r.member
  · intro k hk
    rw [PMF.pure_bind]
    exact r.resume hk

theorem frame_at (hj : j ≤ ticks n) (hv : v ∈ (run H j s).support) :
    SameOutside (writes dst n) s.mem v.mem :=
  r.targets.frame j hj v hv

theorem preserved_at (hj : j ≤ ticks n) (hv : v ∈ (run H j s).support) :
    v.mem 240 = (n : ℤ) ∧ v.mem 242 = (L : ℤ) ∧ v.mem 245 = (base : ℤ) ∧
      MatVec.Inputs base src w U z v.mem :=
  r.entry.preserved (r.frame_at hj hv)

theorem operands :
    LinftySVP.Algorithm.LinkedBounds.PrefixBounds H s (ticks n) (dst+n)
      ((window L w dst n).env (s.pc+54)).width :=
  (r.span _ le_rfl).prefix

theorem time : t.time ≤ s.time + priceBound L.size w dst.size s.pc.size n :=
  (r.span _ le_rfl).time.trans (Nat.add_le_add_left (r.entry.price s.pc) _)

theorem time_bound : t.time ≤ s.time + overhead L w dst.size s.pc.size :=
  r.time.trans (Nat.add_le_add_left (price_le r.entry.rank_le ..) _)

theorem elapsed : t.time = s.time + (t.time - s.time) ∧
    t.time - s.time ≤ overhead L w dst.size s.pc.size := by
  have mono := FasterSVP.RAM.run_time_mono H _ s t r.member
  have paid := r.time_bound
  omega

/-- No earlier prefix can have halted. Both counters are monotone up to
the exact return, even in a larger program that may later change memory. -/
theorem counters_at (hj : j ≤ ticks n) (hv : v ∈ (run H j s).support) :
    v.halted = false ∧ s.time ≤ v.time ∧ v.time ≤ t.time ∧
      s.peak ≤ v.peak ∧ v.peak ≤ t.peak := by
  obtain ⟨u, hu, tail⟩ := run_support_extend H s v hj hv
  rw [r.run_eq, PMF.mem_support_pure_iff] at hu
  subst u
  obtain ⟨a,b⟩ := FasterSVP.RAM.run_mono H _ s v hv
  obtain ⟨c,d⟩ := FasterSVP.RAM.run_mono H _ v t tail
  refine ⟨?_, a, c, b, d⟩
  by_contra bad
  rw [run_halted _ _ _ (Bool.eq_true_of_not_eq_false bad), PMF.mem_support_pure_iff] at tail
  exact bad (tail ▸ r.live)

/-- The first real instruction is a constant write. It starts valid sparse
accounting even if the caller's recorded peak is smaller than its memory. -/
theorem after_first {k : ℕ} (hv : v ∈ (run H (k+1) s).support) :
    WellFormed v ∧ v.peak ≤ max s.peak (space s.mem) + 2 * (v.time - s.time) := by
  have fetch : H[s.pc]? = some (.const 216 1) := r.here 0 (by rw [program_length]; decide)
  rw [Nat.add_comm k 1, run_add, run_one, step_const H s _ _ r.running fetch,
    PMF.pure_bind] at hv
  have wf : WellFormed (constState s 216 1) := advance_wellFormed ..
  have growth : space (s.mem.update 216 1) ≤
      space s.mem + 2 * (1 + addressBits 216 + bits 1) :=
    exec_space_growth (.const 216 1) s.mem s.pc
  have first : (constState s 216 1).peak + 2 * s.time ≤
      max s.peak (space s.mem) + 2 * (constState s 216 1).time := by
    change max s.peak (space (s.mem.update 216 1)) + 2*s.time ≤
      max s.peak (space s.mem) + 2*(s.time + (1 + addressBits 216 + bits 1))
    omega
  have bound := run_peak_time_invariant H k _ v _ _ wf first hv
  exact ⟨Verdict.run_wellFormed H k wf hv, by omega⟩

theorem well : WellFormed t := by
  have pos : 0 < ticks n := by rw [ticks_eq]; omega
  exact (r.after_first (k := ticks n - 1) (by rw [Nat.sub_add_cancel pos]; exact r.member)).1

/-- Relative sparse peak for every dirty state, including arbitrary initial
clock and peak metadata. The zero-step prefix is included. -/
theorem peak_at (hj : j ≤ ticks n) (hv : v ∈ (run H j s).support) :
    v.peak ≤ max s.peak (space s.mem) + 2 * (v.time - s.time) ∧
    v.peak ≤ max s.peak (space s.mem) + 2 * overhead L w dst.size s.pc.size := by
  have time := (r.counters_at hj hv).2.2.1
  have paid := r.time_bound
  have rel : v.peak ≤ max s.peak (space s.mem) + 2 * (v.time - s.time) := by
    cases j with
    | zero =>
      obtain rfl : v = s := (PMF.mem_support_pure_iff ..).mp hv
      omega
    | succ k => exact (r.after_first hv).2
  exact ⟨rel, by omega⟩

theorem peak : t.peak ≤ max s.peak (space s.mem) + 2 * overhead L w dst.size s.pc.size :=
  (r.peak_at le_rfl r.member).2

theorem peak_bound (wf : WellFormed s) :
    t.peak ≤ s.peak + 2 * overhead L w dst.size s.pc.size := by
  simpa only [max_eq_left (show space s.mem ≤ s.peak from wf)] using r.peak

end Return

#print axioms placed
#print axioms Return.row
#print axioms Return.resume
#print axioms Return.counters_at
#print axioms Return.elapsed
#print axioms Return.segment
#print axioms Return.preserved_at
#print axioms Return.operands
#print axioms Return.time_bound
#print axioms Return.peak_at
#print axioms Return.well
#print axioms Return.peak_bound

end CVPRelease.Transport
