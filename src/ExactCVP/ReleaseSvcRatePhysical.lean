import ExactCVP.ReleaseSvcRateQuery

/-!
# An issued query on the caller's RAM

The price bounds the original coupled run, on success and failure alike.
The saved change of basis and multiplier in the law describe a mathematical
postprocessing of the returned array. Their execution is a separate host cost.
-/

namespace CVPRelease.SvcRate

open CVP.Parameters Guest CVPRelease.Flow
open LinftySVP.Algorithm (Program State run)
open LinftySVP.Algorithm.Structured (SameOutside At)
open RSA.RAM.Lib (PrefixIn)
open RSA.RAM.Lib.Compose (Runs)
open Parse.Dynamic (domain)
open ShortBits (cap)
open scoped ENNReal

variable {m n u L f p out d : ℕ} {H S : Program} {s : State} {ρ : ℝ}
  {A : Spec.Basis m n} {bits : NetTape.Tape n u} {q : NetTape.Call m n}
  {μ : PMF (Exit Simulation.Mark)} {y : Exit Simulation.Mark}
  {T : Cost} {guestBound charge : ℕ}

/-- The physical call uses the observation at the actual length. The two
uniform bounds outside the run are for analysis and resumption only. -/
structure Served (H S : Program) (f p out d : ℕ) (s : State) (q : NetTape.Call m n)
    (T : Cost) (guestBound charge : ℕ) (μ : PMF (Exit Simulation.Mark)) : Prop where
  execution : Decode.Run H S f p out d n s (Spec.svpBits q.query)
    (T n (Spec.svpBits q.query).length) μ
  law : (μ.map (Decode.readExit n d)).map (fun z => q.decode (NetCall.unpack z.value)) =
    NetTape.answer (NetCall.service S T) (.ask q)
  success : (2 : ℝ≥0∞) / 3 ≤ μ.toOuterMeasure {z | Decode.Success q.query d z}
  price_le : Decode.price f p s.pc S.length (Spec.svpBits q.query).length
    (T n (Spec.svpBits q.query).length) ≤ charge
  guest : ∀ z ∈ μ.support, z.value.guest.halted = true ∧
    z.value.guest.time ≤ guestBound ∧ z.value.guest.peak ≤ guestBound

namespace Served

variable (r : Served H S f p out d s q T guestBound charge μ)
include r

/-- Resumption at a common budget uses each path's actual return tick. -/
theorem segment : Segment H s charge μ :=
  r.execution.physical.weaken ((ticks_le_price ..).trans r.price_le)

/-- All the observations are made on one path, including malformed replies.
The clean bank and input survive and the next PC is the true fall-through. -/
theorem exit (hy : y ∈ μ.support) :
    y.ticks ≤ charge ∧ y.state ∈ (run H y.ticks s).support ∧
    y.state.time ≤ s.time + charge ∧ y.state.peak ≤ s.peak + 2 * charge ∧
    y.state.halted = false ∧ y.state.pc = s.pc + (115 + 16 * S.length) ∧
    Regs f 0 y.state.mem ∧ Clean f y.state.mem ∧
    Decode.Frame f out d (cap (Spec.svpBits q.query).length) s.mem y.state.mem ∧
    (∀ i ≤ (Spec.svpBits q.query).length, y.state.mem (p+i) = s.mem (p+i)) ∧
    (y.state.mem 2 = 1 ↔ y.state.mem 225 = 1 ∧ y.state.mem 9 = 1 ∧ y.state.mem 11 = ↑n) := by
  have h := r.execution.valid y hy
  exact ⟨r.segment.bounded y hy, h.reachable, h.elapsed.trans (Nat.add_le_add_left r.price_le _),
    h.peak.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 r.price_le) _),
    h.live, h.next, h.regs, h.clean, h.frame, h.input, r.execution.register_iff hy⟩

/-- Recover the actual tag exit and the fixed decoder text at its installed
PC. The write prefix and frame use the number of fields actually committed.
No initial contents are prescribed for the destination or scratch words. -/
theorem suffix (hy : y ∈ μ.support) :
    let x := Spec.svpBits q.query
    let C := cap x.length
    ∃ ν, Tags.Run H S f p out s x (T n x.length) ν ∧
      ∃ z ∈ ν.support, y.value = z.value ∧
        ∃ fs tail j, y.ticks = z.ticks + j ∧ z.state.pc = Decode.entry s.pc S.length ∧
          At H z.state.pc (Decode.image z.state.pc) ∧ run H j z.state = PMF.pure y.state ∧
          PrefixIn Decode.text z.state.mem j (domain d fs.length) ∧
          SameOutside (domain d fs.length) z.state.mem y.state.mem ∧
          Runs (Decode.window f C) Decode.text z.state.mem (Decode.fuel C) (domain d fs.length)
            (Decode.Result n C out d y.value.guest.mem fs tail) ∧
          Decode.Result n C out d y.value.guest.mem fs tail y.state.mem := by
  obtain ⟨ν, tags, link⟩ := r.execution.linked
  obtain ⟨z, hz, same, fs, tail, j, ret, ticks⟩ := link y hy
  exact ⟨ν, tags, z, hz, same, fs, tail, j, ticks, (tags.valid z hz).next,
    ret.placed, ret.law, ret.pre, ret.frame, ret.runs, ret.result⟩

end Served

/-- The physical segment, the decoded distribution and both resource bounds
are uniform over all accepted mobility tapes and all legal host placements. -/
theorem issued {F P I K : Cost} (hs : Spec.ExactSVP S ρ)
    (full : LinearIndependent ℚ A.col) (ask : NetTape.prepare A u bits = .ask q)
    (hk : (Spec.svpBits A).length + u ≤ K n L)
    (hf : f ≤ F n L) (hp : p ≤ P n L) (hb : s.pc ≤ I n L)
    (pl : Placed H s.pc (Decode.code s.pc S))
    (st : Decode.Start f p out d n s (Spec.svpBits q.query)) :
    ∃ μ, Served H S f p out d s q (Rect.cost hs) (Rect.queryCap (Rect.cost hs) n (K n L))
      (queryPrice S (Rect.cost hs) F P I K n L) μ := by
  obtain ⟨μ, physical, law, success⟩ := NetCall.issued hs A full ask pl st
  refine ⟨μ, physical, law, success, issued_price_le S (Rect.cost hs) full ask hk hf hp hb, ?_⟩
  obtain ⟨modulus, pos, width, z, prepared, _⟩ := NetTape.prepare_witness A ask
  let : NeZero modulus := ⟨pos.ne'⟩
  intro y hy
  have mem : y.value.guest ∈ (Rect.states S (Rect.cost hs) q.query).support := by
    rw [Rect.states, ← physical.exactLaw]
    exact (PMF.mem_support_map_iff ..).mpr ⟨y, hy, rfl⟩
  obtain ⟨halt, time, peak⟩ := Rect.issued_resources A hs full width prepared _ mem
  have le := queryCap_mono (Rect.cost hs) n hk
  exact ⟨halt, time.trans le, peak.trans le⟩

#print axioms NetCall.host
#print axioms Served.segment
#print axioms Served.exit
#print axioms Served.suffix
#print axioms issued

end CVPRelease.SvcRate
