import ExactCVP.ReleaseDecodeGate

/-!
# An SVP call returning on the caller's machine

The mark retains the exact guest state. Each physical exit has its own
number of elapsed ticks, and resumption consumes just the remaining fuel.
No outcome is discarded, resampled or padded with caller instructions.
-/

namespace CVPRelease.Decode

open Guest CVPRelease.Flow Simulation
open LinftySVP.Algorithm (Program State Memory WellFormed addressBits run execute bits
  peak_le_initial_plus_twice_elapsed)
open LinftySVP.Algorithm.Structured (At SameOutside)
open CVPBase.Encoding
open Parse.Dynamic (domain mem_domain)
open ShortBits (cap)

/-- The only additional fuel is a linear function of the output capacity. -/
def ticks (l T : ℕ) := Tags.ticks l T + fuel (cap l)

/-- The existing allowance plus a polynomial in input length and address width. -/
def price (F p pc size l T : ℕ) :=
  Tags.price F p pc size l T + overhead F (cap l)

theorem price_eq (F p pc size l T : ℕ) :
    price F p pc size l T = Tags.price F p pc size l T +
      (1 + 3 * addressBits F + (l^2 + 5 * addressBits F + 6)^2 + 7) * (22 * l^2 + 18) := by
  rw [price, overhead, fuel, ShortBits.cap_eq]

/-- The final table is the only new array that may change. The exclusion
uses the actual count, even for replies ending in a partial field. -/
def Frame (F out d C : ℕ) (m v : Memory) : Prop :=
  ∀ i < F, 12 ≤ i → i ≠ 217 → (i < 220 ∨ 240 ≤ i) → i ≠ 256 →
    (i < out ∨ out+C < i) → (i < d ∨ d + (v 11).toNat ≤ i) → v i = m i

structure Delivered (H : Program) (F p out d n size T : ℕ) (s : State) (x : List Bool)
    (y : Exit Mark) : Prop where
  live : y.state.halted = false
  next : y.state.pc = s.pc + (115 + 16 * size)
  well : WellFormed y.state
  result : ∃ fs tail, Result n (cap x.length) out d y.value.guest.mem fs tail y.state.mem
  copied : Export.Result out (cap x.length) y.value.journal.length y.value.guest.mem y.state.mem
  regs : Regs F 0 y.state.mem
  clean : Clean F y.state.mem
  frame : Frame F out d (cap x.length) s.mem y.state.mem
  input : ∀ i ≤ x.length, y.state.mem (p+i) = s.mem (p+i)
  elapsed : y.state.time ≤ s.time + price F p s.pc size x.length T
  peak : y.state.peak ≤ s.peak + 2 * price F p s.pc size x.length T
  reachable : y.state ∈ (run H y.ticks s).support

/-- Retain the full intermediate law as well as the association of
physical outcomes to their actual setup, scan and rank test. -/
structure Run (H G : Program) (F p out d n : ℕ) (s : State) (x : List Bool) (T : ℕ)
    (ν : PMF (Exit Mark)) : Prop where
  physical : Segment H s (ticks x.length T) ν
  exactLaw : ν.map Simulation.result = execute G x (T+1)
  valid : ∀ y ∈ ν.support, Delivered H F p out d n G.length T s x y
  linked : ∃ μ, Tags.Run H G F p out s x T μ ∧
    ∀ y ∈ ν.support, ∃ z ∈ μ.support, y.value = z.value ∧
      ∃ fs tail j, Returned H F out d n (cap x.length) y.value.guest.mem
        z.state y.state fs tail j ∧ y.ticks = z.ticks + j

variable {H G : Program} {s t : State} {F p out d n T j C size : ℕ} {x : List Bool}
  {total correct : Memory → Prop} {μ ν : PMF (Exit Mark)} {y : Exit Mark}
  {g v : Memory} {fs : List Signed} {tail : List Bool}

theorem Returned.count_lt (h : Returned H F out d n C g s t fs tail j) :
    fs.length < C := by
  have := h.source.short
  have := h.result.parsed.split.count
  omega

theorem Returned.bank (h : Returned H F out d n C g s t fs tail j)
    (fr : SameOutside (domain d fs.length) s.mem v)
    (cl : Clean F s.mem) : Clean F v := by
  have := h.source.room
  have := h.source.layout.dst
  have := h.count_lt
  exact fun i hi => (fr _ (by rw [mem_domain]; omega)).trans (cl i hi)

theorem Returned.exported (h : Returned H F out d n C g s t fs tail j)
    (fr : SameOutside (domain d fs.length) s.mem v)
    {k : ℕ} (old : Export.Result out C k g s.mem) :
    Export.Result out C k g v := by
  have := h.source.low
  have := h.source.sep
  have := Tags.count_le C k g
  unfold Tags.count at this
  exact ⟨(fr _ (by rw [mem_domain]; omega)).trans old.status,
    (fr _ (by rw [mem_domain]; omega)).trans old.header,
    fun i hi => (fr _ (by rw [mem_domain]; omega)).trans (old.payload i hi)⟩

private theorem deliver (st : Start F p out d n s x)
    (gate : Tags.Delivered H F p out size T s x y)
    (reserve : y.state.time + addressBits (Tags.gatePC s.pc size) * fuel (cap x.length) ≤
      s.time + Tags.price F p s.pc size x.length T)
    (h : Returned H F out d n (cap x.length) y.value.guest.mem y.state t fs tail j)
    (path : t ∈ (run H (y.ticks+j) s).support) :
    Delivered H F p out d n size T s x ⟨y.value, t, y.ticks+j⟩ := by
  have low := st.aboveControl
  have above := st.above
  have sep := st.sep
  have after := gate.next
  have pc : y.state.pc = Tags.gatePC s.pc size + 22 := by unfold Tags.gatePC; omega
  have time := h.time pc
  have upper : t.time ≤ s.time + price F p s.pc size x.length T := by unfold price; omega
  have peak := peak_le_initial_plus_twice_elapsed H _ s t st.well path
  have regs : Regs F 0 t.mem :=
    ⟨(h.frame _ (by rw [mem_domain]; omega)).trans gate.regs.1,
      (h.frame _ (by rw [mem_domain]; omega)).trans gate.regs.2.1,
      (h.frame _ (by rw [mem_domain]; omega)).trans gate.regs.2.2⟩
  refine ⟨h.live, ?_, Export.well_after st.well path, ⟨fs, tail, h.result⟩,
    h.exported h.frame gate.result, regs, h.bank h.frame gate.clean, ?_, ?_,
    upper, show t.peak ≤ _ by omega, path⟩
  · change t.pc = _
    rw [h.pc, after]
    omega
  · intro i hi base hs own ctrl away dst
    change i < d ∨ d + (t.mem 11).toNat ≤ i at dst
    rw [h.result.parsed.count, Int.toNat_natCast] at dst
    exact (h.frame _ (by rw [mem_domain]; omega)).trans (gate.frame i hi hs own away)
  · intro i hi
    exact (h.frame _ (by rw [mem_domain]; omega)).trans (gate.input i hi)

/-- Every supported tag exit is continued in place. The choices below
select witnesses to deterministic runs for the joint distribution. -/
theorem call (pl : Placed H s.pc (code s.pc G)) (st : Start F p out d n s x)
    (sol : Spec.Trial G x T total correct) :
    ∃ ν, Run H G F p out d n s x T ν := by
  classical
  obtain ⟨first, last⟩ := parts pl
  obtain ⟨μ, r, reserve⟩ := run_gate first st.vector sol
  have all (y : Exit Mark) : ∃ j t, y ∈ μ.support → ∃ fs tail,
      Returned H F out d n (cap x.length) y.value.guest.mem y.state t fs tail j := by
    by_cases hy : y ∈ μ.support
    · have ret := r.valid y hy
      have here : At H y.state.pc (image y.state.pc) := by rw [ret.next]; exact last
      obtain ⟨fs, tail, j, t, h⟩ := placed_run here ret.live (source_of_run st r hy)
      exact ⟨j, t, fun _ => ⟨fs, tail, h⟩⟩
    · exact ⟨0, y.state, fun h => (hy h).elim⟩
  choose k finish spec using all
  let exit := fun y : Exit Mark => Exit.mk y.value (finish y) (y.ticks + k y)
  have phys : Segment H s (ticks x.length T) (μ.map exit) := by
    apply Export.continue_segment r.physical finish k
    intro z hz
    obtain ⟨_, _, h⟩ := spec z hz
    exact ⟨h.law, h.duration⟩
  refine ⟨μ.map exit, phys, ?_, ?_, μ, r, ?_⟩
  · rw [PMF.map_comp]
    exact r.exactLaw
  · intro z hz
    have path := phys.physical _ hz
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    obtain ⟨_, _, h⟩ := spec y hy
    exact deliver st (r.valid y hy) (reserve y hy) h path
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    obtain ⟨fs, tail, h⟩ := spec y hy
    exact ⟨y, hy, rfl, fs, tail, k y, h, rfl⟩

namespace Run

variable (r : Run H G F p out d n s x T ν)
include r

theorem reports (hy : y ∈ ν.support) :
    Tags.Reports (y.state.mem 2) (Accepts n (cap x.length) y.value.guest.mem) := by
  obtain ⟨_, _, res⟩ := (r.valid y hy).result
  exact res.reports

theorem accept_iff (hy : y ∈ ν.support) :
    y.state.mem 2 = 1 ↔ ∃ fs : List Signed, Spec.Stores y.value.guest.mem (true :: pack fs) ∧
      (true :: pack fs).length ≤ x.length^2 ∧ fs.length = n := by
  rw [← ShortBits.cap_eq]
  exact (r.reports hy).2

theorem accepted (hy : y ∈ ν.support) (ok : y.state.mem 2 = 1) :
    y.state.mem 225 = 1 ∧ y.state.mem 9 = 1 ∧ y.state.mem 11 = ↑n ∧
      y.state.mem 7 = ↑(d+n) ∧ ∀ i : Fin n, bits (y.state.mem (d+i.val)) < cap x.length := by
  obtain ⟨_, _, res⟩ := (r.valid y hy).result
  exact res.accepted ok

theorem answer (hy : y ∈ ν.support) {z : Spec.Coeff n}
    (stored : Spec.Stores y.value.guest.mem (Spec.answer z))
    (fit : (Spec.answer z).length ≤ cap x.length) :
    y.state.mem 2 = 1 ∧ y.state.mem 9 = 1 ∧ y.state.mem 11 = ↑n ∧
      y.state.mem 7 = ↑(d+n) ∧ RSA.RAM.Lib.WordsAt y.state.mem d (List.ofFn z) ∧
      ∀ i : Fin n, y.state.mem (d+i.val) = z i := by
  obtain ⟨_, _, res⟩ := (r.valid y hy).result
  exact res.answer stored fit

theorem observed (hy : y ∈ ν.support) :
    observe n d y.state.mem = reply n (cap x.length) y.value.guest.mem := by
  obtain ⟨_, _, res⟩ := (r.valid y hy).result
  exact res.observed

/-- A joint law, retaining correlations with the entire standalone guest state. -/
theorem jointLaw :
    ν.map (fun y => (Simulation.result y, observe n d y.state.mem)) =
      (execute G x (T+1)).map (fun a => (a, reply n (cap x.length) a.mem)) := by
  rw [← r.exactLaw, PMF.map_comp, PMF.map, PMF.map]
  apply CVPRelease.Flow.bind_on
  intro y hy
  simp only [Function.comp_apply, r.observed hy, Simulation.result]

theorem replyLaw :
    ν.map (fun y => observe n d y.state.mem) =
      (execute G x (T+1)).map (fun a => reply n (cap x.length) a.mem) := by
  rw [← r.exactLaw, PMF.map_comp, PMF.map, PMF.map]
  apply CVPRelease.Flow.bind_on
  intro y hy
  simp only [Function.comp_apply, r.observed hy, Simulation.result]

end Run

#print axioms price_eq
#print axioms call
#print axioms Run.accept_iff
#print axioms Run.accepted
#print axioms Run.answer
#print axioms Run.jointLaw
#print axioms Run.replyLaw

end CVPRelease.Decode
