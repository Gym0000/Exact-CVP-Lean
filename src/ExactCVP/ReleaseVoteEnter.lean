import ExactCVP.ReleaseWalkState
import ExactCVP.ReleaseHashBlock
import ExactCVP.ReleaseOutStream
import ExactCVP.ReleaseVoteEnterBoundary

/-!
# Physical entry to an amplified signed ZWT query

* `enter` is one closed text of length 119. `code_eq` resolves both halves
  at the caller's absolute PC, with the stream starting at offset 68.
* `runs` takes the raw resident inputs and a caller window. `enter_exact`
  gives the actual instruction count and tighter write set. `enter_runs`
  and `runs_of_bounds` use the bundled `Pending` predicate.
* `charged_placed` chooses a sufficient window. `placed` accepts any
  sufficient window and PC limit. `placed_exact` also gives an exact span.
* `entry` and `site_entry` hand this state to the immediately following
  vote. The latter uses the memory reader from the flat walk interface.

No instruction is inserted between the generator and encoder or between
the encoder and the vote. The bank is clean on entry and stays clean.
-/

namespace CVPRelease.VoteEnter

open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

variable {N P base dst p F h r k : ℕ} {x : Block N} {c : WalkState.State}
  {m u : Memory} {W : Window} {q : Walk.Query P}

/-- Raw ABI and a static write allowance in an arbitrary window. All input
magnitude bounds follow from the stated walk, side and table hypotheses.
The library postcondition supplies the complete repeat interface for any
live, well-formed machine state with this returned memory. -/
theorem runs (hN : 0 < N) (hp : 2 ≤ P) (fit : N ≤ P)
    (enc : BlockABI.Encoded m base x) (fixed : WalkState.Fixed m N P base dst h r)
    (cursor : c.At h P m) (valid : c.Valid h) (ask : c.phase = .ask)
    (legal : Walk.Valid (c.query hN x P h r)) (hx : Fits x h) (hr : r < P^10 * 2^(h+3))
    (low : 258 ≤ base) (tables : base + 3*N^2 ≤ dst) (fields : dst + 1 + 3*P^2 ≤ p)
    (room : p + OutStream.capacity false (OutStream.zwtCount P) (OutStream.zwtWidth P) ≤ F)
    (dest : m 204 = (p : ℤ)) (rounds : m 218 = (Vote.repetitions k : ℤ))
    (ptr : m 219 = (p : ℤ)) (bank : m 220 = (F : ℤ)) (clean : Guest.Clean F m)
    (hi : p + capacity P ≤ W.hi) (hw : 11*WalkState.width h P + 1 ≤ W.width) :
    let q := c.query hN x P h r
    Runs W enter m (ticks P) (allowance dst p P) (fun u =>
      Complete hN x P base dst h r c p F k m u ∧
      WalkState.requested hN P m = q ∧
      ∀ t : State, t.mem = u → t.halted = false → WellFormed t →
        Repeat.Start F p (Vote.repetitions k) t (Signed.wire q)) := by
  have b : Pending hN x P base dst h r c p F k m :=
    ⟨⟨enc, fixed, cursor, dest, rounds, ptr, bank, clean⟩,
      ⟨low, tables, fields, room⟩, hp, fit, hx, hr, valid, ask, legal⟩
  apply (enter_runs b hi hw).result
  intro u _ done
  refine ⟨done, b.read, ?_⟩
  rintro t rfl live wf
  exact done.start live wf

/-- Explicit placement and charge, with no window or query legality
obligation on the caller. The fixed allowance and the actual wire frame
are available together. The upper bound on fuel is never spent past the
live return to the first instruction of the continuation. -/
theorem charged_placed {H : Program} {s : State} {pc : ℕ}
    (hN : 0 < N) (hp : 2 ≤ P) (fit : N ≤ P)
    (enc : BlockABI.Encoded s.mem base x) (fixed : WalkState.Fixed s.mem N P base dst h r)
    (cursor : c.At h P s.mem) (valid : c.Valid h) (ask : c.phase = .ask)
    (hx : Fits x h) (hr : r < P^10 * 2^(h+3))
    (low : 258 ≤ base) (tables : base + 3*N^2 ≤ dst) (fields : dst + 1 + 3*P^2 ≤ p)
    (room : p + capacity P ≤ F)
    (dest : s.mem 204 = (p : ℤ)) (rounds : s.mem 218 = (Vote.repetitions k : ℤ))
    (ptr : s.mem 219 = (p : ℤ)) (bank : s.mem 220 = (F : ℤ)) (clean : Guest.Clean F s.mem)
    (live : s.halted = false) (well : WellFormed s) (pos : s.pc = pc)
    (here : Guest.Placed H pc (code pc)) :
    let q := c.query hN x P h r
    let cap := charge (window h P p) (pc+119) P
    ∃ t d, Adaptive.Move H (allowance dst p P) cap s t d ∧
      run H d.ticks s = PMF.pure t ∧ t.pc = pc + 119 ∧
      Repeat.Start F p (Vote.repetitions k) t (Signed.wire q) ∧
      Complete hN x P base dst h r c p F k s.mem t.mem ∧
      SameOutside (allowance dst p P) s.mem t.mem ∧
      PrefixIn enter s.mem d.ticks (allowance dst p P) ∧
      d.ticks ≤ 844 * P^2 * (1+P.log2) ∧ d.time = t.time - s.time ∧
      t.time ≤ s.time + cap.time ∧ t.peak ≤ s.peak + 2 * cap.time ∧
      ∀ j ≤ d.ticks, ∀ z ∈ (run H j s).support,
        Preserved s.mem z.mem N base ∧ BlockABI.Encoded z.mem base x ∧ Guest.Clean F z.mem := by
  subst pc
  have b : Pending hN x P base dst h r c p F k s.mem :=
    ⟨⟨enc, fixed, cursor, dest, rounds, ptr, bank, clean⟩,
      ⟨low, tables, fields, room⟩, hp, fit, hx, hr, valid, ask,
      WalkState.State.query_valid valid hN x hp r⟩
  obtain ⟨t, d, ret⟩ := placed (W := window h P p) b le_rfl le_rfl live well here le_rfl
  obtain ⟨clock, time, _, peak⟩ := ret.bounds well
  refine ⟨t, d, ret.move, ret.move.path.run_eq, ret.pc, ret.start, ret.done, ret.move.frame,
    prefixIn_mono ret.localWrites (writes_allowed b.legal), ret.move.bound.1.trans (ticks_le hp),
    clock, time, peak, ?_⟩
  intro j hj z hz
  obtain ⟨kept, saved, _⟩ := ret.kept_at b hj hz
  exact ⟨saved, kept.encoded, kept.clean⟩

#print axioms HashBlock.program
#print axioms OutStream.stream
#print axioms enter
#print axioms code
#print axioms linked
#print axioms enter_coinFree
#print axioms enter_size
#print axioms code_eq
#print axioms code_length
#print axioms linked_length
#print axioms linked_placed
#print axioms parts
#print axioms side_width
#print axioms stream_width
#print axioms input_widths
#print axioms encoded_bits
#print axioms Pending.input_bits
#print axioms field_widths
#print axioms wire_fits
#print axioms cost_eq
#print axioms cost_le
#print axioms ticks_eq
#print axioms capacity_eq
#print axioms ticks_le
#print axioms capacity_le
#print axioms storage_le
#print axioms width_eq
#print axioms Layout.source_end
#print axioms Layout.fields_end
#print axioms Layout.dst_low
#print axioms Layout.p_low
#print axioms Layout.hash
#print axioms Layout.stream
#print axioms Layout.fits
#print axioms packed
#print axioms layout_iff
#print axioms writes_allowed
#print axioms mem_allowance
#print axioms allowance_card
#print axioms footprint_le
#print axioms preserved
#print axioms Preserved.encoded
#print axioms clean_of_frame
#print axioms unused
#print axioms Resident.keep
#print axioms Pending.request
#print axioms Pending.read
#print axioms stream_exact
#print axioms enter_exact
#print axioms enter_prefix
#print axioms enter_runs
#print axioms runs_of_bounds
#print axioms runs
#print axioms charge_time
#print axioms charge_le
#print axioms Complete.start
#print axioms Complete.source
#print axioms Complete.after
#print axioms placed
#print axioms placed_exact
#print axioms Return.frame_at
#print axioms Return.bounds
#print axioms Return.enlarge
#print axioms Return.kept_at
#print axioms Return.bounds_at
#print axioms Return.resume
#print axioms charged_placed
#print axioms repeat_mono
#print axioms call_fits
#print axioms entry
#print axioms site_entry
#print axioms Boundary.host
#print axioms Boundary.last_valid
#print axioms Boundary.relocate_well
#print axioms Boundary.fixture
#print axioms Boundary.high_fields
#print axioms Boundary.high_wire
#print axioms Boundary.high_length
#print axioms Boundary.high_cost
#print axioms Boundary.dirty
#print axioms Boundary.host_placed
#print axioms Boundary.dirty_max
#print axioms Boundary.signs
#print axioms Boundary.zero_wire
#print axioms Boundary.zero_cost
#print axioms Boundary.zero_first
#print axioms Boundary.square_fields
#print axioms Boundary.square_length
#print axioms Boundary.equal_sides

end CVPRelease.VoteEnter
