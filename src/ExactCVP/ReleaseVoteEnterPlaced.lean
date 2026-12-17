import ExactCVP.ReleaseVoteEnterRuns

/-!
# Placed return of the entry connector

The host limit prices absolute jumps. The static code length, observation
ticks and charged clock difference are three separate quantities.
-/

namespace CVPRelease.VoteEnter

open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open Adaptive (Charge Move)

variable {N P base dst p F h r k : ℕ} {x : Block N} {c : WalkState.State}
  {m u : Memory} {W : Window} {q : Walk.Query P}
variable {hN : 0 < N} {H : Program} {s t z : State} {d : Charge} {lim j : ℕ}

/-- A fixed pair of allowances for all visits to the same call site. -/
def charge (W : Window) (lim P : ℕ) : Charge :=
  ⟨ticks P, W.unit lim * ticks P⟩

theorem charge_time (W : Window) (lim P : ℕ) :
    (charge W lim P).time =
      (1 + 3 * addressBits (max W.hi lim) +
        (W.width + addressBits (max W.hi lim) + 3)^2) * ticks P := rfl

theorem charge_le (hp : 2 ≤ P) (W : Window) (lim : ℕ) :
    (charge W lim P).time ≤
      (1 + 3 * addressBits (max W.hi lim) +
        (W.width + addressBits (max W.hi lim) + 3)^2) * (844 * P^2 * (1+P.log2)) :=
  Nat.mul_le_mul_left (W.unit lim) (ticks_le hp)

/-- The host sees the actual move, a live vote entry and a tight prefix
frame. The static allowance in the move can be enlarged by the caller. -/
structure Return (W : Window) (lim : ℕ) (H : Program) (s t : State) (d : Charge)
    (hN : 0 < N) (x : Block N) (P base dst h r : ℕ) (c : WalkState.State) (p F k : ℕ) : Prop where
  move : Move H (allowance dst p P) (charge W lim P) s t d
  pc : t.pc = s.pc + 119
  done : Complete hN x P base dst h r c p F k s.mem t.mem
  start : Repeat.Start F p (Vote.repetitions k) t (Signed.wire (c.query hN x P h r))
  targets : WritePrefix H s d.ticks (writes dst p (c.query hN x P h r))
  localWrites : PrefixIn enter s.mem d.ticks (writes dst p (c.query hN x P h r))
  operands : LinkedBounds.PrefixBounds H s d.ticks W.hi (W.env lim).width
  fuel : d.ticks ≤ cost (c.query hN x P h r)
  price : d.time ≤ W.unit lim * cost (c.query hN x P h r)

namespace Return

variable (a : Return W lim H s t d hN x P base dst h r c p F k)
include a

theorem frame_at (hj : j ≤ d.ticks) (hz : z ∈ (run H j s).support) :
    SameOutside (writes dst p (c.query hN x P h r)) s.mem z.mem :=
  a.targets.frame j hj z hz

/-- At every supported prefix the full walk input is still available.
This includes the guest bank, every vote register and all three source tables. -/
theorem kept_at (b : Pending hN x P base dst h r c p F k s.mem)
    (hj : j ≤ d.ticks) (hz : z ∈ (run H j s).support) :
    Resident x P base dst h r c p F (Vote.repetitions k) z.mem ∧
      Preserved s.mem z.mem N base ∧
      ∀ i : ℕ, p + 1 + (Signed.wire (c.query hN x P h r)).length ≤ i → z.mem i = s.mem i := by
  have tight := a.frame_at hj hz
  have fr := tight.mono (writes_allowed b.legal)
  exact ⟨b.toResident.keep b.layout fr, preserved b.layout fr, unused b.layout tight⟩

theorem resume (enough : d.ticks ≤ j) : run H j s = run H (j-d.ticks) t := by
  conv_lhs => rw [← Nat.add_sub_of_le enough, run_add, a.move.path.run_eq, PMF.pure_bind]

/-- The charge is the clock difference of the returned path. -/
theorem bounds (wf : WellFormed s) :
    d.time = t.time - s.time ∧ t.time ≤ s.time + (charge W lim P).time ∧
      t.peak ≤ s.peak + 2 * d.time ∧ t.peak ≤ s.peak + 2 * (charge W lim P).time := by
  have mem : t ∈ (run H d.ticks s).support := by rw [a.move.path.run_eq, PMF.mem_support_pure_iff]
  have := peak_le_initial_plus_twice_elapsed H _ s t wf mem
  have := a.move.path.time
  have := a.move.bound.2
  omega

/-- No early halt. Time, sparse peak and accounting validity also hold
at intermediate instructions, before scratch has been overwritten. -/
theorem bounds_at (wf : WellFormed s) (hj : j ≤ d.ticks) (hz : z ∈ (run H j s).support) :
    z.halted = false ∧ WellFormed z ∧ z.time ≤ s.time + d.time ∧
      z.peak ≤ s.peak + 2 * d.time := by
  obtain ⟨v, hv⟩ := (run H (d.ticks-j) z).support_nonempty
  have later : v ∈ (run H d.ticks s).support := by
    rw [← Nat.add_sub_of_le hj, run_add]
    exact (PMF.mem_support_bind_iff ..).mpr ⟨z, hz, hv⟩
  rw [a.move.path.run_eq, PMF.mem_support_pure_iff] at later
  subst v
  have time := FasterSVP.RAM.run_time_mono H _ z t hv
  have := a.move.path.time
  have := peak_le_initial_plus_twice_elapsed H _ s z wf hz
  refine ⟨?_, Verdict.run_wellFormed H _ wf hz, by omega, by omega⟩
  by_contra wrong
  rw [run_halted H _ z (Bool.eq_true_of_not_eq_false wrong), PMF.mem_support_pure_iff] at hv
  exact wrong (hv ▸ a.start.live)

theorem enlarge {E : Finset ℕ} {cap : Charge} (sub : allowance dst p P ⊆ E)
    (bound : (charge W lim P).fits cap) : Move H E cap s t d :=
  ⟨a.move.path.enlarge sub, a.move.bound.1.trans bound.1, a.move.bound.2.trans bound.2⟩

end Return

/-- Arbitrary host and PC, with the library certificate eliminated by the
adaptive connector interface. The smaller write set remains available. -/
theorem placed (b : Pending hN x P base dst h r c p F k s.mem)
    (hi : p + capacity P ≤ W.hi) (hw : width h P ≤ W.width)
    (live : s.halted = false) (wf : WellFormed s) (here : Guest.Placed H s.pc (code s.pc))
    (limit : s.pc+119 ≤ lim) :
    ∃ t d, Return W lim H s t d hN x P base dst h r c p F k := by
  let q := c.query hN x P h r
  obtain ⟨u, path, done⟩ := enter_exact b hi hw
  have cert := path.runs (post := Complete hN x P base dst h r c p F k s.mem) done
  let cap : Charge := ⟨cost q, W.unit lim * cost q⟩
  obtain ⟨t, d, move, pc, out, _, pre⟩ := Adaptive.move_of_runs (cap := cap)
    cert live here (L := lim) limit le_rfl le_rfl
  have fuel : d.ticks ≤ cost q := move.bound.1
  obtain ⟨v, _, _, _, span⟩ := path.steps s rfl
  have ops := (span H live here lim limit).prefix
  have bound := cost_le b.legal
  refine ⟨t, d, ⟨move.path.enlarge (writes_allowed b.legal), fuel.trans bound,
    move.bound.2.trans (Nat.mul_le_mul_left (W.unit lim) bound)⟩,
    pc, out, out.start move.path.live (move.well wf), move.path.writes, pre, ?_,
    fuel, move.bound.2⟩
  exact fun i lt => ops i (lt.trans_le fuel)

/-- The exact breakpoint is available as well, with a span for *every*
price limit on the same path. This version fixes the observation count
before eliminating the steps witness. -/
theorem placed_exact (b : Pending hN x P base dst h r c p F k s.mem)
    (hi : p + capacity P ≤ W.hi) (hw : width h P ≤ W.width)
    (live : s.halted = false) (wf : WellFormed s) (here : Guest.Placed H s.pc (code s.pc)) :
    let q := c.query hN x P h r
    ∃ t : State, ∀ lim, s.pc+119 ≤ lim →
      Span W lim H s t (cost q) ∧
      Return W lim H s t ⟨cost q, t.time-s.time⟩ hN x P base dst h r c p F k := by
  intro q
  obtain ⟨u, path, done⟩ := enter_exact b hi hw
  obtain ⟨t, mem, pc, running, spans⟩ := path.steps s rfl
  subst u
  have pre := path.writes H s rfl live here
  refine ⟨t, fun lim limit => ?_⟩
  have span := spans H live here lim limit
  have mem : t ∈ (run H (cost q) s).support := by rw [span.run, PMF.mem_support_pure_iff]
  have mono := FasterSVP.RAM.run_time_mono H _ s t mem
  have price := Nat.sub_le_iff_le_add'.mpr span.time
  have bound := cost_le b.legal
  exact ⟨span, ⟨⟨span.run, running live, (Nat.add_sub_of_le mono).symm,
    writePrefix_mono pre (writes_allowed b.legal)⟩, bound,
    price.trans (Nat.mul_le_mul_left _ bound)⟩, pc, done,
    done.start (running live) (Verdict.run_wellFormed H _ wf mem),
    pre, path.writes, span.prefix, le_rfl, price⟩

end CVPRelease.VoteEnter
