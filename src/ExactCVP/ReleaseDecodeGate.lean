import ExactCVP.ReleaseDecodeRun

/-!
# Accounting across the scan boundary

Two jump targets per round and two on exit suffice for the tag gate.
The remaining placement allowance pays for relocation of the decoder.
This refinement keeps the same physical tag call and guest law.
-/

namespace CVPRelease.Decode

open Guest CVPRelease.Flow Simulation
open LinftySVP.Algorithm (Program State Memory addressBits space)
open Tags (gatePC)

variable {H G : Program} {F p out d pc cap T n j : ℕ} {s t : State} {g : Memory}
  {x : List Bool} {total correct : Memory → Prop} {μ ν : PMF (Exit Mark)} {y : Exit Mark}

private theorem target (pc a : ℕ) :
    addressBits (pc+a) ≤ addressBits (0+a) + 2 * addressBits pc := by
  by_cases eq : pc = 0
  · rw [eq]; omega
  have pos : 0 < addressBits pc := Nat.size_pos.mpr (Nat.pos_of_ne_zero eq)
  rw [zero_add]
  have := Clear.bits_add_le pc a
  omega

private theorem loop_price (out pc : ℕ) (g : Memory) (j : ℕ) (a z : ℤ) :
    Tags.loopCost out pc g j a z ≤ Tags.loopCost out 0 g j a z +
      4 * addressBits pc * (1+j) := by
  have test := target pc 10
  induction j generalizing a z with
  | zero =>
    have := target pc 19
    rw [Tags.loopCost, Tags.loopCost, Tags.exitCost, Tags.exitCost]
    omega
  | succ j ih =>
    have := target pc 8
    have rest := ih (Tags.keep a (g (j+1))) (g (j+1))
    rw [Tags.loopCost, Tags.loopCost, Tags.roundCost, Tags.roundCost,
      ← Nat.add_assoc 1 j 1, Nat.mul_succ]
    omega

theorem gate_price (r : Tags.Returned H F out pc cap j g s t) (hg : space g ≤ T) :
    t.time + addressBits pc * fuel cap ≤ s.time + Tags.allowance F pc cap T := by
  let c := Tags.count cap j g
  have lim : c ≤ cap := Tags.count_le ..
  have low := (Tags.bill_bounds r.room r.auth 0 g).2.2.trans
    (Tags.gate_budget hg F 0 cap j)
  have extra := (loop_price out pc g c (s.mem 224) 0).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left lim 1)) _)
  have total : Tags.bill out pc c g (s.mem 224) ≤
      Tags.allowance F 0 cap T + 4 * addressBits pc * (1+cap) := by
    change Tags.setupCost out c (s.mem 224) + Tags.loopCost out 0 g c (s.mem 224) 0 ≤ _ at low
    unfold Tags.bill
    omega
  have spare : Tags.allowance F 0 cap T + 4 * addressBits pc * (1+cap) +
      addressBits pc * fuel cap ≤ Tags.allowance F pc cap T := by
    unfold Tags.allowance fuel
    rw [show addressBits 0 = 0 from rfl]
    simp only [Nat.add_zero, Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
    ring_nf
    omega
  rw [r.path.time]
  change s.time + Tags.bill out pc c g (s.mem 224) + _ ≤ _
  omega

/-- A strengthened time projection of `Tags.Run`. The argument for
coverage still comes from the actual installation journal. -/
theorem run_gate (pl : Placed H s.pc (Tags.callCode s.pc G))
    (st : VectorCall.Start F p out s x) (sol : Spec.Trial G x T total correct) :
    ∃ ν, Tags.Run H G F p out s x T ν ∧ ∀ y ∈ ν.support,
      y.state.time + addressBits (gatePC s.pc G.length) * fuel (ShortBits.cap x.length) ≤
        s.time + Tags.price F p s.pc G.length x.length T := by
  classical
  obtain ⟨first, last⟩ := Tags.parts pl
  obtain ⟨μ, r, limit⟩ := Tags.vector_with_capacity first st sol
  have all (y : Exit Mark) : ∃ t, y ∈ μ.support →
      Tags.Returned H F out (gatePC s.pc G.length) (ShortBits.cap x.length)
        y.value.journal.length y.value.guest.mem y.state t := by
    by_cases hy : y ∈ μ.support
    · obtain ⟨t, gate⟩ := Tags.after_vector st r last hy (limit y hy)
      exact ⟨t, fun _ => gate⟩
    · exact ⟨y.state, fun h => (hy h).elim⟩
  choose final spec using all
  let k := fun y : Exit Mark =>
    Tags.steps (Tags.count (ShortBits.cap x.length) y.value.journal.length y.value.guest.mem)
  let exit := fun y : Exit Mark => Exit.mk y.value (final y) (y.ticks + k y)
  have physical : Segment H s (Tags.ticks x.length T) (μ.map exit) := by
    apply Export.continue_segment r.physical final k
    exact fun y hy => ⟨(spec y hy).path.run_eq, Tags.gate_fuel ..⟩
  refine ⟨μ.map exit, ⟨physical, ?_, ?_, ?_⟩, ?_⟩
  · rw [PMF.map_comp]
    exact r.exactLaw
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    exact Tags.deliver st r sol hy (spec y hy) _
  · intro z hz xs stored fit
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    have gate := spec y hy
    obtain ⟨auth, here⟩ := r.copied y hy _ stored fit
    exact gate.toRaw.ready auth (by rw [gate.saved.view]; exact here)
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    have before := (r.valid y hy).elapsed
    have toll := gate_price (spec y hy) (Tags.trial_space r sol hy)
    change (final y).time + _ ≤ _
    unfold Tags.price
    omega

/-- In addition to the original input and output buffers the host grants
a disjoint array, with the two saved arguments in cells 12 and 13. -/
structure Start (F p out d n : ℕ) (s : State) (x : List Bool) : Prop
    extends vector : VectorCall.Start F p out s x where
  aboveControl : 258 ≤ p
  pos : 0 < n
  rank : n ≤ x.length
  expected : s.mem 12 = ↑n
  dst : s.mem 13 = ↑d
  sep : out + 1 + ShortBits.cap x.length ≤ d
  array : d + ShortBits.cap x.length ≤ F

theorem Start.fit (h : Start F p out d n s x) : n ≤ ShortBits.cap x.length := by
  have pos := h.pos.trans_le h.rank
  exact h.rank.trans (Nat.le_mul_of_pos_right _ pos)

theorem source_of_run (h : Start F p out d n s x) (r : Tags.Run H G F p out s x T ν)
    (hy : y ∈ ν.support) :
    Source F out d n (ShortBits.cap x.length) y.value.guest.mem y.state.mem := by
  have ret := r.valid y hy
  obtain ⟨_, gate⟩ := ret.gate
  have low := h.aboveControl
  have high := h.high
  have above := h.above
  refine ⟨by omega, h.sep, h.array, h.pos, h.fit,
    (ret.frame _ (by omega) (by decide) (by decide) (by omega)).trans h.expected,
    (ret.frame _ (by omega) (by decide) (by decide) (by omega)).trans h.dst,
    gate.toRaw.bit, (r.accept_iff hy).trans marked_iff.symm, gate.ptr,
    ⟨_, Tags.count_le .., gate.len⟩, ?_⟩
  intro ok
  exact r.ready _ hy _ (stream_spec ok).1 (stream_spec ok).2

#print axioms gate_price
#print axioms run_gate
#print axioms source_of_run

end CVPRelease.Decode
